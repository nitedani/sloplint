export function parse(text: string) {
  if (!text) throw new Error('empty input')
  // ^ plain-error-throw
  if (text.length > 100) {
    throw new TypeError('too long')
    // ^ plain-error-throw
  }
  return text
}
