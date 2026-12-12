export function names(): string[] {
  const seen = new Map<string, number>()
  seen.set('a', 1)
  return Object.keys(seen)
  // ^ collection-misuse
}
