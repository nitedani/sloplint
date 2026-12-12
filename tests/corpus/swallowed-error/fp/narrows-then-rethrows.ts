class NotFound extends Error {}
export function find(get: () => string) {
  try {
    return get()
  } catch (e) {
    if (e instanceof NotFound) return null
    throw e
  }
}
