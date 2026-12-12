export function save(user: string, options: RequestInit): Promise<Response>[] {
  return [
    fetch('/users', { method: 'POST', body: JSON.stringify({ user }), headers: { 'content-type': 'application/json' } }),
    fetch('/users', { ...options, body: user }),
  ]
}
