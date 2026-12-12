export function isError(value: unknown) {
  if (typeof value === 'object' && value !== null && 'message' in value) return true
  return false
}
export function hasFetch() {
  return 'fetch' in globalThis ? 'native' : 'polyfill'
}
export function read(request: Request) {
  return 'body' in request ? 'stream' : 'empty'
}
