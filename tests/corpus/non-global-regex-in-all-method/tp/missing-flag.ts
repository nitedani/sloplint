const DIGIT = /\d/
const NUMBER = /\d+/

export function digits(text: string): string[] {
  return [...text.matchAll(NUMBER)].map((m) => m[0])
  // ^ non-global-regex-in-all-method
}

export function stripDigits(text: string): string {
  return text.replaceAll(DIGIT, '')
  // ^ non-global-regex-in-all-method
}

export const stripDots = (text: string): string => text.replaceAll(/\./, '')
// ^ non-global-regex-in-all-method hoist-regex
