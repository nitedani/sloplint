export async function loadPair(user: string, team: string, chunk: string[]): Promise<Response[]> {
  const pair = await Promise.all([user, team].map((url) => fetch(url)))
  const batch = await Promise.all(chunk.map((url) => fetch(url)))
  return [...pair, ...batch]
}
