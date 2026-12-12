export function load(raw: string) {
  const a = JSON.parse(raw) as any
  // ^ double-cast unnecessary-type-assertion
  const b = raw as unknown as number
  // ^ double-cast
  return [a, b]
}
