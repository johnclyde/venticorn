<!-- Modified for Venticorn: wrapping headings and keyboard-accessible navigation. -->
<script lang="ts">
  export let goal: Pick<SearchResponse, "goalName" | "goalRange" | "uri">;
  export let showLocation: (uri: string, range: Range) => void;

  function callback() {
    if (goal.goalRange !== null) {
      showLocation(goal.uri, goal.goalRange);
    }
  }
</script>

{#if goal.goalName === null}
  <h1 class="header">There is no goal.</h1>
{:else if goal.goalRange === null}
  <h1 class="header">{goal.goalName}</h1>
{:else}
  <h1 class="header">
    <button class="goal-link" type="button" on:click={callback}
      >{goal.goalName}</button
    >
  </h1>
{/if}

<style>
  .goal-link {
    display: block;
    width: 100%;
    border: 0;
    padding: 0;
    background: none;
    color: inherit;
    font: inherit;
    text-align: start;
    text-indent: inherit;
    white-space: inherit;
    overflow-wrap: anywhere;
    cursor: pointer;
  }

  .goal-link:hover,
  .goal-link:focus-visible {
    text-decoration: underline;
  }
</style>
