export function mark(request: object) {
  Object.defineProperty(request, Symbol.for('lib.patched'), { value: true, configurable: true })
  return request
}
export function getGlobalObject<T extends object>(key: string, init: T): T {
  const all = (globalThis.__lib_globals = globalThis.__lib_globals || {})
  all[key] ??= init
  return all[key]
}
export function track(state: { count: number }) {
  state.count += 1
}
