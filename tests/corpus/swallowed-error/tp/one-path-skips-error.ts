declare const debug: boolean
export function parse(text: string, log: (e: unknown) => void) {
  try {
    return JSON.parse(text)
    // ^ unsafe-any-leak
  } catch (e) {
    // ^ swallowed-error
    if (debug) {
      log(e)
    }
    return null
  }
}
