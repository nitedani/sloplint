declare function assertUsage(condition: unknown, message: string): asserts condition
class ParseError extends Error {}

export function parse(text: string) {
  assertUsage(text, 'empty input')
  if (text.length > 100) throw new ParseError('too long')
  return text
}
