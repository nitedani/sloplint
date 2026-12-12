export async function cloned(url: string): Promise<unknown[]> {
  const res = await fetch(url)
  const data: unknown = await res.clone().json()
  const text = await res.text()
  return [data, text]
}

export async function either(url: string, raw: boolean): Promise<unknown> {
  const res = await fetch(url)
  if (raw) return await res.text()
  return await res.json()
}
