const shielded = new WeakSet<object>()
export function shield<A extends unknown[]>(fn: (...args: A) => void) {
  // ^ wrapper-registry
  if (shielded.has(fn)) return fn
  const wrapper = (...args: A) => fn(...args)
  shielded.add(wrapper)
  return wrapper
}
