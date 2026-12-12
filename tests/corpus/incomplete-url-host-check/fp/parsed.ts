export async function load(url: string): Promise<Response> {
  if (new URL(url).host !== 'example.com') {
    throw new Error(`refusing ${url}`)
  }
  return fetch(url)
}

export async function prefixed(url: string): Promise<Response> {
  if (!url.startsWith('https://example.com/')) {
    throw new Error(`refusing ${url}`)
  }
  return fetch(url)
}

export function isJson(file: string): boolean {
  return file.endsWith('.json')
}
