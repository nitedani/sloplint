export function search(query: string): Promise<Response> {
  return fetch('/search', { method: 'GET', body: query })
  // ^ invalid-fetch-options
}
