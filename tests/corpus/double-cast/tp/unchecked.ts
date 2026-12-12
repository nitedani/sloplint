export function load(raw: string) {
  const a = JSON.parse(raw) as any
  // ^ double-cast
  const b = raw as unknown as number
  // ^ double-cast
  return [a, b]
}
