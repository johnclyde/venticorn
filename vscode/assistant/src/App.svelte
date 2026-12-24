<!-- Modified for Venticorn: wrapping proof-panel headings with shared styles. -->
<script context="module">
  let vscode = acquireVsCodeApi();
</script>

<script lang="ts">
  import { onMount } from "svelte";
  import HelpView from "./Help.svelte";
  import Goal from "./Goal.svelte";
  import ProofStatus from "./ProofStatus.svelte";
  import ProofStep from "./ProofStep.svelte";

  // These are updated to reflect the last valid responses from the extension.
  let selection: SelectionResponse | null = null;
  let searchResponse: SearchResponse | null = null;
  let infoResult: InfoResult | null = null;
  let help: AssistantHelp = { state: "inactive" };

  function stepsContain(
    steps: Array<ProofStepInfo>,
    step: ProofStepInfo
  ): boolean {
    for (let s of steps) {
      if (
        s.rule === step.rule &&
        JSON.stringify(step.location) === JSON.stringify(s.location)
      ) {
        return true;
      }
    }
    return false;
  }

  function handleSearchResponse(response: SearchResponse) {
    if (response.failure || response.goalName === null) {
      // Failure responses should not reach this point.
      console.error("unexpected upstream failure:", response.failure);
      return;
    }

    if (searchResponse !== null && searchResponse.id !== response.id) {
      // Invalidate the info result
      infoResult = null;
    }

    searchResponse = response;
  }

  function handleInfoResponse(response: InfoResponse) {
    // Only accept info responses that match the current search response.
    if (
      searchResponse === null ||
      response.result === null ||
      response.searchId != searchResponse.id
    ) {
      return;
    }
    infoResult = response.result;
  }

  onMount(() => {
    const handleMessage = (event: MessageEvent) => {
      if (event.data.type === "help") {
        selection = null;
        help = event.data.help;
        searchResponse = null;
        infoResult = null;
        return;
      }
      if (event.data.type === "selection") {
        selection = event.data.response;
        searchResponse = null;
        infoResult = null;
        return;
      }
      if (event.data.type === "search") {
        selection = null;
        handleSearchResponse(event.data.response);
        return;
      }
      if (event.data.type === "info") {
        handleInfoResponse(event.data.response);
        return;
      }
      console.error("unexpected message type:", event.data.type);
    };
    window.addEventListener("message", handleMessage);
    vscode.postMessage({ command: "ready" });
    return () => window.removeEventListener("message", handleMessage);
  });

  function insertProof() {
    if (
      searchResponse === null ||
      searchResponse.status.code === null ||
      searchResponse.status.code.length === 0
    ) {
      console.log("cannot insert proof");
      return;
    }
    vscode.postMessage({
      command: "insertProof",
      searchId: searchResponse.id,
      uri: searchResponse.uri,
      version: searchResponse.version,
      line: searchResponse.proofInsertionLine,
      insertBlock: searchResponse.insertBlock,
      code: searchResponse.status.code,
    });
  }

  function clauseClick(id: number) {
    if (searchResponse === null) {
      return;
    }
    let params: InfoParams = {
      searchId: searchResponse.id,
      clauseId: id,
    };
    vscode.postMessage({ command: "infoRequest", params });
  }

  function randomClause() {
    if (searchResponse === null || searchResponse.status.numActivated === 0) {
      return;
    }

    // Pick a random activated clause
    let id = Math.floor(Math.random() * searchResponse.status.numActivated);
    clauseClick(id);
  }

  function showLocation(uri: string, range: Range) {
    vscode.postMessage({ command: "showLocation", uri, range });
  }

  function pluralize(n: number, noun: string): string {
    let word = n === 1 ? noun : noun + "s";
    return `${n} ${word}`;
  }
</script>

<main>
  {#if selection !== null && selection.steps !== null}
    <Goal goal={selection} {showLocation} />
    {#if selection.steps.length === 0}
      <p>Verified without additional proof steps.</p>
    {:else}
      <table>
        <caption>Checked proof with {pluralize(selection.steps.length, "step")}</caption>
        <thead><tr><th scope="col">Statement</th><th scope="col">Reason</th></tr></thead>
        <tbody>
          {#each selection.steps as step}
            <tr>
              <td>{step.statement}</td>
              <td>
                {#if step.location !== null}
                  <button type="button" on:click={() => {
                    if (step.location) showLocation(step.location.uri, step.location.range);
                  }}>{step.reason}</button>
                {:else}
                  {step.reason}
                {/if}
              </td>
            </tr>
          {/each}
        </tbody>
      </table>
    {/if}
  {:else if selection !== null}
    <Goal goal={selection} {showLocation} />
    {#if selection.building}
      <p role="status">Checking proof…</p>
    {:else}
    <p>No checked proof is available.</p>
    <button type="button" on:click={() => {
      if (selection) vscode.postMessage({ command: "searchSelection", id: selection.id });
    }}>Search for a proof</button>
    {/if}
  {:else if searchResponse === null || searchResponse.goalName === null}
    <HelpView {help} />
  {:else}
    <Goal goal={searchResponse} {showLocation} />
    <hr />
    <br />
    <ProofStatus status={searchResponse.status} on:click={insertProof} />

    {#if searchResponse.status.steps !== null}
      <div class="block">
        <br />
        The full proof has {pluralize(
          searchResponse.status.steps.length,
          "step"
        )}:
        <br />
        {#each searchResponse.status.steps as step}
          <br />
          <ProofStep {step} {clauseClick} {showLocation} />
        {/each}
      </div>
    {/if}
    <br />
    <hr />
    <div class="block">
      <br />
      <button
        on:click={() => {
          infoResult = null;
        }}>Statistics</button
      >
      <button on:click={randomClause}>Random clause</button>
      <br /><br />
      {#if infoResult === null}
        <span
          >Prover status: {searchResponse.status.outcome === null
            ? "Working..."
            : searchResponse.status.outcome}</span
        >
        <br />
        <span>Activated clauses: {searchResponse.status.numActivated}</span>
      {:else}
        <ProofStep step={infoResult.step} {clauseClick} {showLocation} />
        <br />
        {#if infoResult.consequences.length === 0}
          There are no consequences.
        {:else}
          Consequences:<br />
          {#each infoResult.consequences as step}
            <br />
            <ProofStep {step} {clauseClick} {showLocation} />
          {/each}
          {#if infoResult.numConsequences > infoResult.consequences.length}
            <br />
            Truncated. Showing {infoResult.consequences.length} out of {infoResult.numConsequences}
            clauses.
          {/if}
        {/if}
      {/if}
    </div>
  {/if}
</main>

<style>
  table { width: 100%; table-layout: fixed; border-collapse: collapse; }
  caption, th, td { padding: 0.5em 0.4em; }
  td:first-child { white-space: pre-wrap; font-family: var(--vscode-editor-font-family, monospace); }
  th:first-child { width: 66%; }
  tr { border-bottom: 1px solid var(--vscode-panel-border); }
  th, td, caption { text-align: left; vertical-align: top; overflow-wrap: anywhere; }
  td button {
    padding: 0;
    border: none;
    background: none;
    color: var(--vscode-textLink-foreground);
    font: inherit;
    text-align: left;
    cursor: pointer;
  }
  td button:hover, td button:focus-visible { text-decoration: underline; }
</style>
