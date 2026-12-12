export function same(a: string, b: number) {
  return a == String(b)
  // ^ loose-equality
}
