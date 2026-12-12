function deferred<T>() {
  let resolve: (value: T) => void = () => {}
  const promise = new Promise<T>((settle) => {
    resolve = settle
  })
  return { promise, resolve }
}

export async function load(cache: Map<string, Promise<number>>, key: string, run: () => Promise<number>) {
  const cached = cache.get(key)
  if (cached) return await cached
  const { promise, resolve } = deferred<number>()
  // ^ unsettled-promise
  cache.set(key, promise)
  const value = await run()
  resolve(value)
  return value
}
