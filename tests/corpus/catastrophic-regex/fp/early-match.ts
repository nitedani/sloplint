const REPEATED = /(a+)+/
const PREFIXED = /^x(?:\s*\w+){2,}/
const CUBIC = /^\d*\d*\d+$/
const QUADRATIC = /^\d+\d+$/

export function check(text: string): boolean {
  return REPEATED.test(text) || PREFIXED.test(text) || CUBIC.test('12345') || QUADRATIC.test(text)
}
