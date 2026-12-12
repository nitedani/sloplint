function deferred<T>() {
  let resolve: (value: T) => void = () => {}
  let reject: (error: unknown) => void = () => {}
  const promise = new Promise<T>((settle, fail) => {
    resolve = settle
    reject = fail
  })
  return { promise, resolve, reject }
}

export async function load(cache: Map<string, Promise<number>>, key: string, run: () => Promise<number>) {
  const cached = cache.get(key)
  if (cached) return await cached
  const { promise, resolve, reject } = deferred<number>()
  cache.set(key, promise)
  try {
    const value = await run()
    resolve(value)
    return value
  } catch (error) {
    reject(error)
    throw error
  }
}
