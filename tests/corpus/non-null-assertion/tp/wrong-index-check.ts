export function missing(values: string[], index: number) {
  if (index >= values.length) return undefined
  return values[index + 1]!
  // ^ non-null-assertion
}
