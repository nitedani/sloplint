function save(id: string, data: object) {
  return fetch(`/items/${id}`, { method: 'PUT', body: JSON.stringify(data) })
}

function saveItem(id: string, data: object) {
// ^ pure-forwarder
  return save(id, data)
}

const update = async (id: string, data: object) => await save(id, data)
// ^ pure-forwarder

function send(...parts: string[]) {
  return parts.join(' ')
}

const sendAll = (...parts: string[]) => send(...parts)
// ^ pure-forwarder

export function run() {
  return [saveItem('a', {}), update('b', {}), sendAll('c')]
}
