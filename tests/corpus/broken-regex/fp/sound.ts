const DOUBLED = /^(\w+)\s\1$/
const ANY = /^[^]*$/
const EITHER = /^a$|^b$/
const LINES = /a$\n^b/m
const DOLLAR = /\$5/
const SMILE = /^[😀😎]$/u
const ACCENT = /^[áé]$/
const ESCAPED = new RegExp('^\\d+\\.json$')
const RAW = new RegExp(String.raw`^\d+$`)

export function check(text: string, value: string): boolean[] {
  const dynamic = new RegExp(value)
  const joined = new RegExp('^' + value + '$')
  return [DOUBLED, ANY, EITHER, LINES, DOLLAR, SMILE, ACCENT, ESCAPED, RAW, dynamic, joined].map((r) => r.test(text))
}
