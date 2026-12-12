export function load(raw: string) {
// ^ hotspot-function
  const a = JSON.parse(raw) as any
  // ^ double-cast unnecessary-type-assertion unsafe-any-leak
  const b = raw as unknown as number
  // ^ double-cast
  return [a, b]
  // ^ unsafe-any-leak
}
