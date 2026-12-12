const PAIR = /^(\w+):(\w+)$/
export function names(line: string, entries: string[], i: number) {
  const match = PAIR.exec(line)
  if (match) return match[1]! + match[2]!
  if (i >= entries.length) return undefined
  return entries[i]!
}
export function first(values: string[]) {
  if (values.length > 0) return values[0]!
  return undefined
}
