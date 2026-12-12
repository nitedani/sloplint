export function reason(stop: { why: string } | undefined, discardedBy: string | undefined) {
  return discardedBy ?? (stop?.why === 'ended' ? 'body' : 'server')
  // ^ nested-ternary
}
export function pick(a: boolean, b: boolean) {
  return a ? (b ? 'both' : 'a') : 'none'
  // ^ nested-ternary
}
