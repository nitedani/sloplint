export async function both(url: string, other: () => Promise<number>) {
  const response = fetch(url)
  // ^ delayed-rejection
  const count = await other()
  return [count, await response]
}
