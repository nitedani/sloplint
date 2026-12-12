const KEY = Symbol('state')

export function state() {
  return ((globalThis as Record<symbol, unknown>)[KEY] ??= {})
  // ^ local-symbol-key type-assertion
}
