const SMILE = /^[😀😎]$/
// ^ broken-regex
const ACCENT = /^[áé]$/
// ^ broken-regex

export function isFace(text: string): boolean {
  return SMILE.test(text) || ACCENT.test(text)
}
