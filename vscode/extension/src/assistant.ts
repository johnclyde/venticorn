// Modified for Venticorn: isolate proof-search UI and preserve stopped-client guards.
import {
  commands, Disposable, Position, Range, TextDocument, TextEditor, TextEditorRevealType,
  TextEditorSelectionChangeKind, Uri, ViewColumn, WebviewPanel, window, workspace,
} from "vscode";
import * as fs from "fs";
import * as path from "path";
import { LanguageClient } from "vscode-languageclient/node";

const showLocationDecoration = window.createTextEditorDecorationType({
  backgroundColor: "rgba(246, 185, 77, 0.3)",
});

export class Assistant implements Disposable {
  panel: WebviewPanel;
  listener: Disposable;
  disposables: Disposable[];
  currentParams: SelectionParams;
  private currentDocument: TextDocument | undefined;
  distPath: string;
  currentSelectionId: number;
  private availableSearch?: SelectionParams;
  requestViewColumn: number;
  wasDisplayed = false;
  private lastEditor: TextEditor | undefined;

  constructor(private readonly client: LanguageClient, distPath: string) {
    this.distPath = distPath;
    this.lastEditor = window.activeTextEditor;
    this.currentSelectionId = 0;
    this.disposables = [
      commands.registerTextEditorCommand("acorn.showAssistant", (editor) =>
        this.display(editor)
      ),
      commands.registerTextEditorCommand("acorn.displayAssistant", (editor) =>
        this.display(editor)
      ),

      commands.registerTextEditorCommand("acorn.toggleAssistant", (editor) =>
        this.toggle(editor)
      ),
      // Preserve existing user keybindings and command invocations.
      commands.registerTextEditorCommand("acorn.displayInfoView", (editor) =>
        this.display(editor)
      ),
      commands.registerTextEditorCommand("acorn.toggleInfoView", (editor) =>
        this.toggle(editor)
      ),
      commands.registerTextEditorCommand("acorn.displaySearchPanel", (editor) =>
        this.display(editor)
      ),
      commands.registerTextEditorCommand("acorn.toggleSearchPanel", (editor) =>
        this.toggle(editor)
      ),
      window.onDidChangeTextEditorSelection(async (e) => {
        if (
          e.kind === TextEditorSelectionChangeKind.Mouse ||
          e.kind === TextEditorSelectionChangeKind.Keyboard
        ) {
          // We only want to trigger on explicit user actions.
          await this.handleSelection(false);
        }
      }),
      workspace.onDidSaveTextDocument(async (document) => {
        if (document !== this.selectedEditor()?.document) return;
        this.chooseHelp();
        await this.handleSelection(true);
      }),
      window.onDidChangeActiveTextEditor((editor) => {
        if (editor) this.lastEditor = editor;
        if (this.currentParams && this.matchesEditor(this.currentParams)) return;
        this.chooseHelp();
      }),
      workspace.onDidChangeTextDocument((event) => {
        if (event.document === this.selectedEditor()?.document) this.chooseHelp();
      }),
      workspace.onDidCloseTextDocument((document) => {
        if (this.lastEditor?.document === document) {
          this.lastEditor = undefined;
          this.sendHelp({ state: "inactive" });
        }
      }),
    ];
  }

  private selectedEditor(): TextEditor | undefined {
    const active = window.activeTextEditor;
    if (active && !active.document.isClosed) {
      this.lastEditor = active;
      return active;
    }
    // Focusing the webview removes activeTextEditor; retain its open source document.
    const previous = this.lastEditor;
    if (previous && !previous.document.isClosed && workspace.textDocuments.includes(previous.document)) {
      return previous;
    }
    return undefined;
  }

  sendHelp(help: AssistantHelp) {
    this.currentSelectionId++;
    this.currentParams = null;
    this.currentDocument = undefined;
    this.panel?.webview.postMessage({ type: "help", help });
  }

  chooseHelp() {
    const document = this.selectedEditor()?.document;
    if (!document || document.languageId !== "acorn") {
      this.sendHelp({ state: "inactive" });
    } else if (document.uri.scheme !== "file") {
      this.sendHelp({ state: "newDocument" });
    } else if (document.isDirty) {
      this.sendHelp({ state: "unsaved" });
    } else {
      let hasProofText = false;
      for (let line = 0; line < document.lineCount; line++) {
        const text = document.lineAt(line).text.trim();
        if (text.length > 0 && !text.startsWith("//") && !/^(from|import)\b/.test(text)) {
          hasProofText = true;
          break;
        }
      }
      this.sendHelp({ state: hasProofText ? "noSelection" : "newDocument" });
    }
  }

  // Runs a new search based on the current selection.
  // If 'force' is true, we always do it.
  // Otherwise, we only do it if the selection has changed.
  async handleSelection(force: boolean) {
    if (!this.client?.isRunning()) {
      return;
    }
    try {
      let editor = this.selectedEditor();
      if (!editor || editor.document.languageId !== "acorn" ||
          editor.document.uri.scheme !== "file" || editor.document.isDirty) {
        this.chooseHelp();
        return;
      }
      if (!this.panel) {
        return;
      }

      // Clear any showLocation highlighting
      editor.setDecorations(showLocationDecoration, []);

      let uri = editor.document.uri.toString();
      let selectedLine = editor.selection.start.line;
      let version = editor.document.version;

      // Check if the new request would be essentially the same as the last one.
      if (
        !force &&
        this.currentParams &&
        this.currentParams.uri === uri &&
        this.currentParams.selectedLine === selectedLine &&
        this.currentParams.version === version
      ) {
        return;
      }

      this.chooseHelp();
      let id = this.currentSelectionId + 1;
      const params: SelectionParams = { uri, selectedLine, version, id };

      // This view column is probably the one the user is actively writing in.
      // When in doubt, we can use this view column to do code-writing operations.
      this.requestViewColumn = editor.viewColumn;

      await this.requestSelection(params);
    } catch (e) {
      console.error("error during update:", e);
    }
  }

  private matchesEditor(params: SelectionParams): boolean {
    const document = this.selectedEditor()?.document;
    return !!document && document === this.currentDocument && document.languageId === "acorn" &&
      document.uri.scheme === "file" && !document.isDirty &&
      document.uri.toString() === params.uri && document.version === params.version;
  }

  // A checked saved proof needs no interactive search. Poll only while the
  // server is loading this version, and discard replies after an edit or move.
  private async requestSelection(params: SelectionParams) {
    this.currentSelectionId = params.id;
    this.currentParams = params;
    this.currentDocument = this.selectedEditor()?.document;
    const current = () => this.panel && this.currentSelectionId === params.id &&
      this.client?.isRunning() && this.matchesEditor(params);
    while (current()) {
      let response: SelectionResponse;
      try {
        response = await this.client.sendRequest("acorn/selection", params);
      } catch (error) {
        // Older servers may only support interactive search.
        if (current()) await this.sendSearchRequest(params);
        return;
      }
      if (!current()) return;
      if (response.failure || response.id !== params.id || response.uri !== params.uri ||
          response.version !== params.version) {
        this.chooseHelp();
        return;
      }
      if (response.loading) {
        await new Promise(resolve => setTimeout(resolve, 50));
        continue;
      }
      if (response.goals.length === 0) {
        this.chooseHelp();
      } else if (response.goals.every(goal => goal.hasCachedProof && goal.steps !== null)) {
        this.panel?.webview.postMessage({ type: "selection", response });
      } else if (response.building) {
        this.panel?.webview.postMessage({ type: "selection", response });
        await new Promise(resolve => setTimeout(resolve, 1000));
        continue;
      } else {
        if (response.goals.length === 1) this.availableSearch = params;
        this.panel?.webview.postMessage({ type: "selection", response });
      }
      return;
    }
  }

  // Sends a search request to the language server, passing the response on to the webview.
  async sendSearchRequest(params: SearchParams) {
    console.log(
      `search request ${params.id}: ${params.uri} v${params.version} line ${params.selectedLine}`
    );
    this.currentSelectionId = params.id;
    this.currentParams = params;
    this.currentDocument = this.selectedEditor()?.document;

    while (true) {
      if (!this.client?.isRunning()) {
        return;
      }
      let response: SearchResponse = await this.client.sendRequest(
        "acorn/search",
        params
      );

      if (!this.panel || params.id != this.currentSelectionId || !this.matchesEditor(params)) {
        // The request is no longer relevant
        return;
      }
      if (response.failure) {
        console.log("search failure:", response.failure);
        this.chooseHelp();
        return;
      }
      if (!response.loading) {
        this.panel.webview.postMessage({ type: "search", response });
      }

      if (response.status.outcome !== null) {
        // The search is complete.
        return;
      }

      // The search is not complete. Send another request after waiting a bit.
      let ms = 50;
      await new Promise((resolve) => setTimeout(resolve, ms));
      if (!this.panel || params.id != this.currentSelectionId || !this.matchesEditor(params)) {
        return;
      }
    }
  }

  // Handles messages from the webview.
  async handleWebviewMessage(message: any) {
    try {
      if (message.command === "ready") {
        this.chooseHelp();
        await this.handleSelection(true);
        return;
      }
      if (message.command === "searchSelection") {
        const params = this.availableSearch;
        if (!params || params !== this.currentParams || params.id !== message.id ||
            !this.panel || !this.client?.isRunning() || !this.matchesEditor(params)) return;
        this.availableSearch = undefined;
        await this.sendSearchRequest(params);
        return;
      }
      if (message.command === "insertProof") {
        const params = this.currentParams;
        if (!params || !this.matchesEditor(params) || message.uri !== params.uri ||
            message.version !== params.version || message.searchId !== params.id || !this.currentDocument) return;
        await this.insertProof(
          message.uri,
          message.version,
          message.line,
          message.insertBlock,
          message.code,
          params,
          this.currentDocument
        );
        return;
      }

      if (message.command === "infoRequest") {
        const params = this.currentParams;
        if (!this.client?.isRunning() || !params || !this.matchesEditor(params) ||
            message.params.searchId !== this.currentSelectionId) {
          return;
        }
        console.log(`info request for clause ${message.params.clauseId}`);
        let response: InfoResponse = await this.client.sendRequest(
          "acorn/info",
          message.params
        );
        if (!this.panel || this.currentParams !== params || !this.matchesEditor(params) ||
            response.searchId !== this.currentSelectionId) return;
        if (!response.result) {
          console.log(`info request failed: ${response.failure}`);
          return;
        }
        this.panel.webview.postMessage({ type: "info", response });
        return;
      }

      if (message.command === "showLocation") {
        await this.showLocation(message.uri, message.range);
        return;
      }

      console.log("unhandled message:", message);
    } catch (e) {
      console.error("error handling webview message:", e);
    }
  }

  // Heuristically find an editor for the given uri and focus it.
  // If we don't have one open already, open a new one.
  async focusEditor(uri: string): Promise<TextEditor> {
    // Ideally we use an editor that's already visible
    for (let editor of window.visibleTextEditors) {
      if (editor.document.uri.toString() === uri) {
        await window.showTextDocument(editor.document, editor.viewColumn);
        return editor;
      }
    }

    // If the document is open but not visible, we have to guess a view column.
    for (let document of workspace.textDocuments) {
      if (document.uri.toString() === uri) {
        return window.showTextDocument(document, this.requestViewColumn);
      }
    }

    // If the document is not open, open it as a preview.
    let doc = await workspace.openTextDocument(Uri.parse(uri));
    return window.showTextDocument(doc, {
      viewColumn: this.requestViewColumn,
      preview: true,
    });
  }

  async insertAtLineStart(editor: TextEditor, line: number, text: string) {
    let success = await editor.edit((edit) => {
      // Insert the new code itself.
      let insertPos = new Position(line, 0);
      edit.insert(insertPos, text);

      // If the line before our insertion is empty, we want to delete it, so that
      // the net effect is inserting this code at the empty line.
      if (
        line > 0 &&
        editor.document.lineAt(line - 1).text.trim().length === 0
      ) {
        let prevPos = new Position(line - 1, 0);
        edit.delete(new Range(prevPos, insertPos));
      }
    });

    if (!success) {
      window.showErrorMessage("failed to insert proof");
      return;
    }

    // If the line before our insertion is empty, we want to delete it.
    if (line > 0 && editor.document.lineAt(line - 1).text.trim().length === 0) {
      let start = new Position(line - 1, 0);
      let end = new Position(line, 0);
      let success = await editor.edit((edit) => {
        edit.delete(new Range(start, end));
      });
      if (!success) {
        window.showErrorMessage("failed to delete empty line");
        return;
      }
    }
  }

  async insertAtLineEnd(editor: TextEditor, line: number, text: string) {
    let success = await editor.edit((edit) => {
      let insertPos = new Position(
        line,
        editor.document.lineAt(line).text.length
      );
      edit.insert(insertPos, text);
    });

    if (!success) {
      window.showErrorMessage("failed to insert proof");
      return;
    }
  }

  // Inserts a proof at the given line.
  // If insertBlock is true, the inserted code will be wrapped in a "by" block and inserted at
  // the end of the line.
  // If insertBlock is false, the inserted code will be inserted at the start of the line.
  // Either way, any code after the insertion will be shifted down, so that it follows
  // the inserted code.
  async insertProof(
    uri: string,
    version: number,
    line: number,
    insertBlock: boolean,
    code: string[],
    expectedParams: SearchParams,
    expectedDocument: TextDocument
  ) {
    let parts = uri.split("/");
    let filename = parts[parts.length - 1];

    let editor = await this.focusEditor(uri);
    if (!editor) {
      window.showWarningMessage(`${filename} has been closed`);
      return;
    }

    if (this.currentParams !== expectedParams || this.currentDocument !== expectedDocument ||
        editor.document !== expectedDocument || expectedDocument.isClosed ||
        !this.matchesEditor(expectedParams)) return;
    if (editor.document.isDirty || editor.document.version != version) {
      window.showWarningMessage(`${filename} has pending changes`);
      return;
    }

    if (line < 0 || line > editor.document.lineCount) {
      window.showErrorMessage(`invalid line number: ${line}`);
      return;
    }

    let config = workspace.getConfiguration("editor", editor.document.uri);
    let tabSize = config.get("tabSize", 4);
    let tab = " ".repeat(tabSize);
    let lineText = editor.document.lineAt(line).text;

    // Figure out how much to indent at the base level of the inserted code.
    let indentBase = "";
    for (let i = 0; i < lineText.length; i++) {
      if (lineText[i] === " ") {
        indentBase += " ";
        continue;
      }
      if (lineText[i] === "\t") {
        indentBase += tab;
        continue;
      }
      if (lineText[i] === "}" && !insertBlock) {
        // We're inserting into a block that this line closes.
        // So we want the inserted code to be more indented than this line is.
        indentBase += tab;
      }
      break;
    }

    let formatted = [];
    let indentEachLine = insertBlock ? indentBase + tab : indentBase;
    for (let c of code) {
      formatted.push(indentEachLine + c.replace(/\t/g, tab) + "\n");
    }

    if (insertBlock) {
      let text = " by {\n" + formatted.join("") + indentBase + "}";
      await this.insertAtLineEnd(editor, line, text);
    } else {
      await this.insertAtLineStart(editor, line, formatted.join(""));
    }
  }

  // Show a particular location in the codebase.
  async showLocation(uri: string, range: Range) {
    let editor = await this.focusEditor(uri);

    editor.setDecorations(showLocationDecoration, [range]);
    editor.revealRange(range, TextEditorRevealType.InCenterIfOutsideViewport);
  }

  // Open once per activation when an Acorn document becomes active.
  autoDisplay() {
    const editor = window.activeTextEditor;
    if (this.wasDisplayed || !this.client?.isRunning() || editor?.document.languageId !== "acorn") {
      return;
    }
    this.display(editor);
  }

  // Show the assistant itself.
  display(editor: TextEditor) {
    this.wasDisplayed = true;
    let column =
      editor && editor.viewColumn ? editor.viewColumn + 1 : ViewColumn.Two;
    if (column === 4) {
      column = ViewColumn.Three;
    }
    if (this.panel) {
      this.panel.reveal(column);
      return;
    }
    this.panel = window.createWebviewPanel(
      "acornAssistant",
      "Venticorn Assistant",
      { viewColumn: column, preserveFocus: true },
      {
        enableFindWidget: true,
        retainContextWhenHidden: true,
        enableScripts: true,
        localResourceRoots: [Uri.file(this.distPath)],
      }
    );

    this.listener = this.panel.webview.onDidReceiveMessage(
      this.handleWebviewMessage,
      this
    );

    this.panel.onDidDispose(() => {
      this.listener.dispose();
      this.listener = null;
      this.panel = null;
      this.currentSelectionId++;
      this.currentParams = null;
      this.currentDocument = undefined;
    });

    // Set the webview's initial content
    let distPathInWebview = this.panel.webview.asWebviewUri(
      Uri.file(this.distPath)
    );
    let indexPath = Uri.file(path.join(this.distPath, "index.html"));
    let html = fs.readFileSync(indexPath.fsPath, "utf8");
    // Restrict the webview to packaged resources. The host supplies the correct
    // resource origin for desktop, remote workspaces, and browser-based hosts.
    const attribute = (value: string) => value.replace(/&/g, "&amp;")
      .replace(/"/g, "&quot;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
    const source = attribute(this.panel.webview.cspSource);
    const policy = `default-src 'none'; img-src ${source}; style-src ${source}; script-src ${source}; base-uri ${source};`;
    // The policy precedes all resources, including the base URL.
    let injected = html.replace(
      "<head>",
      `<head>\n<meta http-equiv="Content-Security-Policy" content="${policy}">\n<base href="${attribute(distPathInWebview.toString())}/">`
    );
    this.panel.webview.html = injected;

    // Always reissue the search request on panel open.
    this.chooseHelp();
    this.handleSelection(true);
  }

  toggle(editor: TextEditor) {
    if (this.panel) {
      this.panel.dispose();
      this.panel = null;
      return;
    }

    this.display(editor);
  }

  dispose() {
    for (let subscription of this.disposables) {
      subscription.dispose();
    }
    this.panel?.dispose();
  }
}
