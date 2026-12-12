export function load(read: () => string) {
  try {
    return read()
  } catch (error) {
    throw new Error('could not load the config')
    // ^ dropped-error-cause
  }
}
