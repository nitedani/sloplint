export function load(raw: string): { port: number } {
  const value = JSON.parse(raw)
  // ^ unsafe-any-leak
  return value
  // ^ unsafe-any-leak
}
