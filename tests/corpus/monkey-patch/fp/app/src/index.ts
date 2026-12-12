export function install(request: { json(): Promise<unknown> }) {
// ^ hotspot-function
  request.json = async () => ({})
  // ^ async-without-await
  Object.defineProperty(globalThis, 'fetchPatched', { value: true })
  Array.prototype.at = function () {
      return this
      // ^ unsafe-any-leak
  }
}
