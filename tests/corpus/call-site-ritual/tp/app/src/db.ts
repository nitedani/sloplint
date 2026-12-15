export function open(name: string) {
  return { name }
}

export function lock(name: string) {
  // ^ unread-response-body-leak
  void fetch(`/locks/${name}`, { method: 'POST' })
}
