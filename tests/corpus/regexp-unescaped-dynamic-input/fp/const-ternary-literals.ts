export function buildRouteRegex(path: string) {
  const suffix = path.endsWith('/*') ? '(?:$|/)' : path.endsWith('*') ? '' : '/?$'
  return new RegExp(`^/api${suffix}`)
}
