export function shieldLegacy(fn: () => void) {
  // ^ compat-shim
  return fn
}
export function getRequestContext() {
  return {}
}
export const getPageContext = getRequestContext
// ^ compat-shim
// Kept for backward compatibility with the 0.x plugin API.
// ^ compat-shim
export const API = 1
type Fn = () => void
type Args = string[]
export function shield(a: Fn | Args, b: Args | Fn) {
  // ^ compat-shim
  if (typeof a === 'function') return [a, b]
  return [b, a]
}
/** @deprecated use getRequestContext */
// ^ compat-shim
export function getContext() {
  return { scope: 'page' }
}
