export async function user(id: string): Promise<unknown> {
  const res = await fetch(`https://api.example.com/users/${id}`)
  // ^ unchecked-fetch-status
  return await res.json()
}
