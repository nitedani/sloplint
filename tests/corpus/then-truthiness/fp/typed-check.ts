export function isThenable(x: any): x is PromiseLike<unknown> {
  // ^ any-type
  return typeof x?.then === 'function'
}
export function chain(p: Promise<number>, done: (n: number) => void) {
  p.then(done)
  const then = p.then ?? null
  return then
}
