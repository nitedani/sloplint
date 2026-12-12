export function load(read: () => string) {
  try {
    return read()
  } catch (e) {
    throw new Error('could not load the config', { cause: e })
  }
}
export function loadOrFail(read: () => string) {
  try {
    return read()
  } catch {
    throw new Error('could not load the config')
    // ^ dropped-error-cause
  }
}
