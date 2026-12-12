export function isThenable(x: any): x is PromiseLike<unknown> {
  // ^ any-type
  return typeof x?.then === 'function'
  // ^ unsafe-any-leak
}
export function chain(p: Promise<number>, done: (n: number) => void) {
// ^ hotspot-function
  p.then(done)
  // ^ floating-promise then-chain
  const then = p.then ?? null
  // ^ unbound-method unnecessary-condition single-use-alias
  return then
}
