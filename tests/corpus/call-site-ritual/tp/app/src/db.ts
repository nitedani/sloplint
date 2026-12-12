export function open(name: string) {
  return { name }
}

export function lock(name: string) {
  void fetch(`/locks/${name}`, { method: 'POST' })
}
