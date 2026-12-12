async function load(id: string): Promise<string> {
  const response = await fetch(`/users/${id}`)
  // ^ unchecked-fetch-status
  return response.text()
} // ^ unchecked-fetch-status

async function fetchUser(id: string): Promise<string> {
  try {
    return await load(id)
  } catch (error) {
    // ^ log-and-rethrow
    console.error('fetchUser failed', error)
    throw error
  }
}

export async function page(id: string): Promise<string> {
  try {
    return await fetchUser(id)
  } catch (error) {
    console.error('page failed', error)
    return 'error'
  }
}
