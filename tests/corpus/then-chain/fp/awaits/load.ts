export async function load(url: string) {
  try {
    const response = await fetch(url)
    return await response.json()
    // ^ unsafe-any-leak
  } catch (error) {
    throw new Error('load failed', { cause: error })
  }
}
