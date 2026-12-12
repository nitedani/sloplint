export function load(raw: string): { port: number } {
  const value = JSON.parse(raw)
  // ^ unsafe-any-leak single-use-alias
  return value
  // ^ unsafe-any-leak
}
