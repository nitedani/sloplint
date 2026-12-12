export function report(kind: string, count: number) {
  if (kind == 'a') return 'first'
  // ^ loose-equality
  if (count != 3) return 'other'
  // ^ loose-equality
  const result = `${kind}:${count}`
  // ^ single-use-alias
  return result
}
