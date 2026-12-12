const DIGITS = /\d/g
const NUMBERS = /\d+/g
const DIGIT = /\d/

export function digits(text: string, pattern: RegExp): string[] {
  return [...text.matchAll(NUMBERS), ...text.matchAll(pattern)].map((m) => m[0])
}

export function stripDigits(text: string): string {
  return text.replaceAll(DIGITS, '').replaceAll('-', '').replace(DIGIT, '')
}
