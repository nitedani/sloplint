declare const cache: Map<string, number>
declare function measure(key: string): number

export function sizeOfA(key: string) {
  let size = cache.get(key)
// ^ duplicate-code
  if (size === undefined) {
    size = measure(key)
    cache.set(key, size)
  }
  console.debug(key, size)
  return size * 2
}

export function sizeOfB(key: string) {
  let size = cache.get(key)
  if (size === undefined) {
    size = measure(key)
    cache.set(key, size)
  }
  console.debug(key, size)
  return size * 2
}

export function sizeOfC(name: string) {
  let length = cache.get(name)
  if (length === undefined) {
    length = measure(name)
    cache.set(name, length)
  }
  console.debug(name, length)
  return length * 2
}

export function sizeOfD(id: string) {
  let n = cache.get(id)
  if (n === undefined) {
    n = measure(id)
    cache.set(id, n)
  }
  console.debug(id, n)
  return n * 2
}
