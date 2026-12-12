export function isEmpty(names: string[]): boolean {
  const seen = new Set(names)
  return 0 > seen.size || 0 <= names.length
  // ^ impossible-length-check impossible-length-check
}
