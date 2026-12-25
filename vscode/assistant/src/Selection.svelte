<script lang="ts">
  import Goal from "./Goal.svelte";

  export let selection: SelectionResponse;
  export let showLocation: (uri: string, range: Range) => void;
  export let search: (id: number) => void;
</script>

  <Goal goal={selection} {showLocation} />
  {#if selection.steps !== null}
    {#if selection.steps.length === 0}
      <p>Verified without additional proof steps.</p>
    {:else}
      <table>
        <caption>Checked proof with {selection.steps.length} {selection.steps.length === 1 ? "step" : "steps"}</caption>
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
  {:else}
    {#if selection.building}
      <p role="status">Checking proof…</p>
    {:else}
    <p>No checked proof is available.</p>
    <button type="button" on:click={() => {
      search(selection.id);
    }}>Search for a proof</button>
    {/if}
  {/if}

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
