/** @deprecated use getRequestContext, see https://example.com/migrate */
export function getContext() {
  return { scope: 'page', ...getRequestContext() }
}
export function getRequestContext() {
  return {}
}
export function isCompatible(version: string) {
  return version.startsWith('1.')
}
