export async function both(url: string, other: () => Promise<number>) {
  const [response, count] = await Promise.all([fetch(url), other()])
  return [count, response]
}

export async function first(url: string, other: (status: number) => Promise<number>) {
  const response = await fetch(url)
  const count = await other(response.status)
  return [count, response]
}
