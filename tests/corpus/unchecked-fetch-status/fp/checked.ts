export async function checked(id: string): Promise<unknown> {
  // ^ unread-response-body-leak
  const res = await fetch(`https://api.example.com/users/${id}`)
  if (!res.ok) throw new Error(`user ${id}: ${res.status}`)
  return await res.json()
}

export async function fixed(): Promise<unknown> {
  const res = await fetch('https://api.example.com/health')
  return await res.json()
}

export async function handedOut(id: string) {
  return await fetch(`https://api.example.com/users/${id}`)
}
