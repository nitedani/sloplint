export function load(read: () => string) {
  try {
    return read()
  } catch (error) {
    throw new Error('could not load the config', { cause: error })
  }
}
export function parse(read: () => string) {
  try {
    return JSON.parse(read())
    // ^ unsafe-any-leak
  } catch (error) {
    throw new SyntaxError(`bad config: ${String(error)}`)
  }
}
export function retry(read: () => string) {
  try {
    return read()
  } catch (error) {
    const fail = () => {
      throw new Error('a nested function throws for its own reasons')
    }
    fail()
    throw error
  }
}
