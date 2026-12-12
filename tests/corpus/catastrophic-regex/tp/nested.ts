const WORDS = /^(\w+\s?)*$/
// ^ catastrophic-regex
const REPEATED = new RegExp('^(a+)+$')
// ^ catastrophic-regex

export function isWords(text: string): boolean {
  return WORDS.test(text) || REPEATED.test(text)
}
