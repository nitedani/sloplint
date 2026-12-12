const NUMBER = /^\d*\d*\d+$/
// ^ catastrophic-regex

export function isNumber(text: string): boolean {
  return NUMBER.test(text.trim())
}
