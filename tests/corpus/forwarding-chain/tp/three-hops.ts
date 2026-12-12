function load(id: string) {
  return fetch(`/api/${id}`)
}

function fetchItem(id: string) {
// ^ pure-forwarder forwarding-chain
  return getItem(id)
}

function getItem(id: string) {
// ^ pure-forwarder
  return readItem(id)
}

function readItem(id: string) {
// ^ pure-forwarder
  return load(id)
}

export const item = fetchItem('a')
