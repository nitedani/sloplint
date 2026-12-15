async function loadGlobalContext(id: string) {
  return fetch(`/context/${id}`)
}

// Resolves to nothing: the caller waits for the load without seeing its result.
async function awaitGlobalContext(id: string) {
  // ^ unread-response-body-leak
  await loadGlobalContext(id)
}

function track(event: string) {
  return navigator.sendBeacon('/track', event)
}

function fire(event: string) {
  track(event)
}

export function run() {
  return [awaitGlobalContext('a'), fire('b')]
  // ^ confusing-void-expression
}
