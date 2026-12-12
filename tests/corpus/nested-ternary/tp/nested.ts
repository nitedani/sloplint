export function reason(stop: { why: string } | undefined, discardedBy: string | undefined) {
  return discardedBy ?? (stop?.why === 'ended' ? 'body' : 'server')
  // ^ nested-ternary
}
export function size(n: number) {
  return n > 100 ? 'large' : n > 10 ? 'medium' : 'small'
  // ^ nested-ternary
}
