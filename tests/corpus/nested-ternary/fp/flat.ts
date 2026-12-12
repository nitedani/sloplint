export function size(n: number) {
  if (n > 100) return 'large'
  return n > 10 ? 'medium' : 'small'
}
export function label(name: string | undefined, fallback: string) {
  return name ?? fallback
}
export function count(a: boolean, b: boolean) {
  return (a ? 1 : 0) + (b ? 1 : 0)
}
