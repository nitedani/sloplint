const cache = new Map<string, string>()

export function read(key: string, load: (key: string) => string) {
  return new Promise<string>((resolve) => {
  // ^ unsettled-promise
    const hit = cache.get(key)
    if (hit !== undefined) return hit
    // ^ promise-executor-return
    resolve(load(key))
  })
}

export const ready = new Promise((resolve) => resolve)
// ^ promise-executor-return
