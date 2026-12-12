declare function send(path: string, body: object): Promise<Response>

export async function saveUser(user: { id: string; name: string }) {
  const body = { id: user.id, name: user.name.trim() }
// ^ duplicate-code
  if (!body.name) throw new Error('a user needs a name')
  const response = await send('/users', body)
  if (!response.ok) throw new Error(`saving failed: ${response.status}`)
  const saved = await response.json()
  console.info('saved', saved.id)
  return saved
}

// The same body under other names: a one-to-one renaming of locals.
export async function saveTeam(team: { id: string; name: string }) {
  const payload = { id: team.id, name: team.name.trim() }
  if (!payload.name) throw new Error('a team needs a name')
  const result = await send('/teams', payload)
  if (!result.ok) throw new Error(`saving failed: ${result.status}`)
  const stored = await result.json()
  console.info('saved', stored.id)
  return stored
}
