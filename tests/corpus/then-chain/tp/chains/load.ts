declare function report(error: unknown): never

export function load(url: string) {
  return fetch(url).then((response) => response.json()).catch(report)
  // ^ then-chain
}
export async function ping(url: string) {
  const response = await fetch(url)
  return response.text().then((text) => text.length)
  // ^ then-chain
}
