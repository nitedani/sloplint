export function perEnvironmentState<State>(initial: (env: object) => State) {
  const stateMap = new WeakMap<object, State>()
  return function (env: object) {
    if (stateMap.has(env)) {
      return stateMap.get(env)
    }
    const created = initial(env)
    stateMap.set(env, created)
    return created
  }
}

export function bucketCache(key: string) {
  const cache = new Map<string, string[]>()
  let list = cache.get(key)
  if (!list) {
    list = []
    cache.set(key, list)
  }
  return list
}
