export function remember(key, value) {
  const cache = new Map()
  cache[key] = value
  // ^ collection-misuse
  return cache
}
