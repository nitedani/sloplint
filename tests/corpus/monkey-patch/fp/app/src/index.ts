export function install(request: { json(): Promise<unknown> }) {
  request.json = async () => ({})
  Object.defineProperty(globalThis, 'fetchPatched', { value: true })
  Array.prototype.at = function () {
      return this
  }
}
