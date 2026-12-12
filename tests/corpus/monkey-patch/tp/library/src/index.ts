export function install(request: { json(): Promise<unknown> }) {
  request.json = async () => ({})
  // ^ monkey-patch
  Object.defineProperty(globalThis, 'fetchPatched', { value: true })
  // ^ monkey-patch
  Array.prototype.at = function () {
    // ^ monkey-patch
    return this
  }
}
