const cache = new WeakMap<object, number>()
export function size(value: object) {
  const known = cache.get(value)
  if (known !== undefined) return known
  const computed = Object.keys(value).length
  cache.set(value, computed)
  return computed
}
