const KEY = Symbol.for('my-lib.state')

export function state() {
  return ((globalThis as Record<symbol, unknown>)[KEY] ??= {})
  // ^ type-assertion
}
