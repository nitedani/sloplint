declare function load(): Promise<string>
export async function read() {
  try {
    return await load()
  } catch (error) {
    throw new Error('read failed', { cause: error })
  }
}
export function readLater() {
  return load()
}
