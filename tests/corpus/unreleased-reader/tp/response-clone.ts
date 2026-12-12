export async function readJson(url: string) {
  const res = await fetch(url)
  const copy = res.clone()
  // ^ unreleased-reader
  if (res.status === 204) return undefined
  return copy.json()
  // ^ unsafe-any-leak
}

export async function readText(upstream: Response) {
  const copy = upstream.clone()
  // ^ unreleased-reader
  if (upstream.status === 204) return ''
  return copy.text()
}

export async function readBlob(url: string) {
  const page_res = await fetch(url)
  const copy = page_res.clone()
  // ^ unreleased-reader
  if (page_res.status === 204) return undefined
  return copy.blob()
}
