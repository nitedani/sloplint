export async function both(url: string): Promise<unknown[]> {
  const res = await fetch(url)
  const data: unknown = await res.json()
  const text = await res.text()
  // ^ use-after-close
  return [data, text]
}
