export function parse<T>(raw: string): T {
  // ^ single-use-type-parameter
  return JSON.parse(raw)
  // ^ unsafe-any-leak
}
