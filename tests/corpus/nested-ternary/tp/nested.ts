export function reason(stop: { why: string } | undefined, discardedBy: string | undefined) {
  return discardedBy ?? (stop?.why === 'ended' ? 'body' : 'server')
  // ^ nested-ternary
}
export function size(n: number) {
  return n > 1000 ? 'huge' : n > 100 ? 'large' : n > 10 ? 'medium' : 'small'
  // ^ nested-ternary
}
export function pick(a: boolean, b: boolean) {
  return a ? (b ? 'both' : 'a') : 'none'
  // ^ nested-ternary
}
