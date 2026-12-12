declare function send(path: string, body: object): Promise<Response>

export async function saveUser(user: { id: string; name: string }) {
// ^ hotspot-function
  const body = { id: user.id, name: user.name.trim() }
// ^ duplicate-code
  if (!body.name) throw new Error('a user needs a name')
  // ^ boolean-coercion-trap
  const response = await send('/users', body)
  if (!response.ok) throw new Error(`saving failed: ${response.status}`)
  const saved = await response.json()
  // ^ unsafe-any-leak
  console.info('saved', saved.id)
  // ^ unsafe-any-leak
  return saved
  // ^ unsafe-any-leak
}

// The same body under other names: a one-to-one renaming of locals.
export async function saveTeam(team: { id: string; name: string }) {
  const payload = { id: team.id, name: team.name.trim() }
  if (!payload.name) throw new Error('a team needs a name')
  // ^ boolean-coercion-trap
  const result = await send('/teams', payload)
  if (!result.ok) throw new Error(`saving failed: ${result.status}`)
  const stored = await result.json()
  // ^ unsafe-any-leak
  console.info('saved', stored.id)
  // ^ unsafe-any-leak
  return stored
  // ^ unsafe-any-leak
}
