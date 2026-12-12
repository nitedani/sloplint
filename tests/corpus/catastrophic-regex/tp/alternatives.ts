const DIGITS = /^(\d|\w)+$/
// ^ catastrophic-regex

export function isCode(text: string): boolean {
  return DIGITS.test(text)
}
