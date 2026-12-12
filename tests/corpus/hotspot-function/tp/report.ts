export function report(kind: string, count: number) {
// ^ hotspot-function
  if (kind == 'a') throw new Error('failed')
  // ^ vague-error-message loose-equality
  if (count != 3) throw new Error('error')
  // ^ vague-error-message loose-equality
  const result = `${kind}:${count}`
  // ^ single-use-alias
  return result
}
