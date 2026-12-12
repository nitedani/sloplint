declare function report(error: unknown): never

export function load(url: string) {
  return fetch(url).then((response) => response.json()).catch(report)
  // ^ then-chain
}
export function ping(url: string) {
  return fetch(url).then((response) => response.ok)
  // ^ then-chain
}
