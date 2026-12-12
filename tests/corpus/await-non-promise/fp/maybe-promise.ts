export async function read(value: number | Promise<number>) {
  const resolved = await value
  return resolved + 1
}
