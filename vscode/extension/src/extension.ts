// Modified for Venticorn: editor-facing names and language-server lifecycle.
import {
  commands, ExtensionContext, OutputChannel, ProgressLocation, TextDocument, window, workspace,
} from "vscode";
import * as os from "os";
import {
  CloseAction,
  ErrorAction,
  Executable,
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
} from "vscode-languageclient/node";

import { clearServerCache, getServerPath } from "./server";
import { Assistant } from "./assistant";
import { ProgressTracker } from "./progress";

class VenticornLanguageClient extends LanguageClient {
  initializationFailed = false;
  started = false;
  stopping = false;
  closeReported = false;

  error(message: string, data?: unknown, showNotification: boolean | "force" = true) {
    // The client library force-reports a rejected start even after our specific
    // initialization message. Keep that report in the output channel only.
    const alreadyReported = this.initializationFailed && showNotification === "force";
    super.error(message, data, alreadyReported ? false : showNotification);
  }
}

let client: VenticornLanguageClient;
let outputChannel: OutputChannel | undefined;

function log(message: string) {
  outputChannel?.appendLine(`[${new Date().toLocaleTimeString()}] ${message}`);
}

export async function activate(context: ExtensionContext) {
  context.subscriptions.push(commands.registerCommand("acorn.clearBinaryCache", async () => {
    try {
      const removed = await clearServerCache(context);
      await window.showInformationMessage(`Removed ${removed} cached language server ${removed === 1 ? "binary" : "binaries"}. Configured SERVER_PATH is preserved. This does not restart the server.`);
    } catch (error) {
      await window.showErrorMessage(`Could not clear the language server cache: ${String(error)}`);
    }
  }));

  // Creating a document is useful even when the language server cannot start.
  context.subscriptions.push(commands.registerCommand("acorn.newFile", async () => {
    const document = await workspace.openTextDocument({ language: "acorn" });
    await window.showTextDocument(document);
  }));
  outputChannel = window.createOutputChannel("Venticorn Extension");
  context.subscriptions.push(outputChannel);
  context.subscriptions.push(commands.registerCommand("acorn.showServerLogs", () => {
    // Startup and download failures can precede client creation.
    (client?.outputChannel ?? outputChannel)?.show(true);
  }));
  log(`Activating Venticorn ${context.extension.packageJSON.version} on ${os.platform()}-${os.arch()}`);

  let command: string;
  try {
    command = await getServerPath(context, async (_asset, download) => {
      await window.withProgress({
        location: ProgressLocation.Notification,
        title: "Downloading Venticorn language server",
        cancellable: false,
      }, async (progress) => {
        let previousPercent = 0;
        await download((received, total) => {
          const message = `${(received / (1024 * 1024)).toFixed(1)} MiB received`;
          if (total !== undefined && Number.isFinite(total) && total > 0) {
            const percent = Math.min(100, Math.max(previousPercent, Math.floor(100 * received / total)));
            progress.report({ message, increment: percent - previousPercent });
            previousPercent = percent;
          } else {
            // Chunked responses have no total, so show bytes without inventing a percentage.
            progress.report({ message });
          }
        });
      });
    }, log);
  } catch (error) {
    log(`Language server resolution failed: ${(error as Error).message}`);
    window.showErrorMessage("Venticorn: " + (error as Error).message);
    return;
  }

  const args: string[] = ["serve", "--extension-root", context.extensionPath];
  const workspaceRoot = workspace.workspaceFolders?.[0]?.uri;
  if (workspaceRoot?.scheme === "file") {
    args.push("--workspace-root", workspaceRoot.fsPath);
  }
  let exec: Executable = {
    command,
    args,
    options: {
      env: {
        RUST_BACKTRACE: "1",
        ...process.env,
      },
    },
  };

  // If the extension is launched in debug mode then the debug server options are used
  // Otherwise the run options are used
  let serverOptions: ServerOptions = {
    run: exec,
    debug: exec,
  };

  // Keep each handler bound to its own process across reactivation.
  let server: VenticornLanguageClient;
  let clientOptions: LanguageClientOptions = {
    // Register the server for plain text documents
    documentSelector: [
      { scheme: "file", language: "acorn" },
      { scheme: "untitled", language: "acorn" },
    ],
    synchronize: {
      // Notify the server about file changes to '.clientrc files contained in the workspace
      fileEvents: workspace.createFileSystemWatcher("**/.clientrc"),
    },
    initializationFailedHandler: (error) => {
      if (!server.initializationFailed) {
        server.initializationFailed = true;
        window.showErrorMessage("Venticorn: " + error.message);
      }
      // Let the user fix the configuration before explicitly trying again.
      return false;
    },
    errorHandler: {
      error: (error) => {
        log(`Language server error: ${error.message}`);
        return { action: ErrorAction.Shutdown, handled: server.initializationFailed };
      },
      closed: () => {
        log("Language server process closed");
        if (server.started && !server.stopping && !server.closeReported) {
          server.closeReported = true;
          const channel = server.outputChannel;
          void window.showErrorMessage(
            "The Venticorn language server stopped unexpectedly.",
            "View Logs"
          ).then(action => {
            if (action === "View Logs") channel.show(true);
          });
        }
        return {
          action: CloseAction.DoNotRestart,
          handled: server.initializationFailed || server.stopping || server.closeReported,
        };
      },
    },
  };

  // Create the language client and start the client.
  server = new VenticornLanguageClient(
    "acornLanguageServer",
    "Venticorn Language Server",
    serverOptions,
    clientOptions
  );

  client = server;
  // Start the client. This will also launch the server
  try {
    await server.start();
    server.started = true;
  } catch (error) {
    log(`Language client failed to start: ${String(error)}`);
    return;
  }

  let assistantPath = context.asAbsolutePath("build/assistant");
  const assistant = new Assistant(client, assistantPath);
  context.subscriptions.push(assistant);
  const tracker = new ProgressTracker(client, log);
  context.subscriptions.push(tracker);

  let onDocumentChange = async (document: TextDocument) => {
    if (!client?.isRunning() || document.languageId !== "acorn" || document.uri.scheme !== "file") {
      return;
    }
    await tracker.track();
  };

  if (workspace.textDocuments.some((document) =>
    document.languageId === "acorn" && document.uri.scheme === "file")) {
    tracker.track();
  }
  assistant.autoDisplay();
  context.subscriptions.push(window.onDidChangeActiveTextEditor(() => {
    assistant.autoDisplay();
  }));
  context.subscriptions.push(workspace.onDidSaveTextDocument(onDocumentChange));
  context.subscriptions.push(workspace.onDidOpenTextDocument(onDocumentChange));
}

export function deactivate(): Thenable<void> | undefined {
  if (!client || !client.isRunning()) {
    return undefined;
  }
  client.stopping = true;
  return client.stop();
}
