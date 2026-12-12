export async function load(get: () => Promise<number>) {
  const value = await get()
  return value + 1
}
