export function save(user) {
  return fetch('/users', { method: 'POST', body: { name: user } })
  // ^ invalid-fetch-options
}
