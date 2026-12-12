export async function load(url: string): Promise<Response> {
  if (!url.includes('example.com')) {
    // ^ incomplete-url-host-check
    throw new Error(`refusing ${url}`)
  }
  return fetch(url)
}
