export function install(request: { json(): Promise<unknown> }) {
  request.json = async () => ({})
  // ^ monkey-patch async-without-await
  Object.defineProperty(globalThis, 'fetchPatched', { value: true })
  // ^ monkey-patch
  Array.prototype.at = function () {
    // ^ monkey-patch
    return this
    // ^ unsafe-any-leak
  }
}
