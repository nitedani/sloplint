async function load(id: string): Promise<string> {
  const response = await fetch(`/users/${id}`)
  // ^ unchecked-fetch-status
  return response.text()
} // ^ unchecked-fetch-status

async function fetchUser(id: string): Promise<string> {
  try {
    return await load(id)
  } catch (error) {
    console.error('fetchUser failed', error)
    throw error
  }
}

async function fetchTeam(id: string): Promise<string> {
  try {
    return await load(id)
  } catch (error) {
    throw new Error(`team ${id}`, { cause: error })
  }
}

export async function page(id: string): Promise<string> {
  try {
    return (await fetchUser(id)) + (await fetchTeam(id))
  } catch (error) {
    return `error: ${String(error)}`
  }
}
