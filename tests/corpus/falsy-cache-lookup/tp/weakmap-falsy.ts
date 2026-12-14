export function perEnvironmentState<State>(initial: (env: object) => State) {
  const stateMap = new WeakMap<object, State>()
  return function (env: object) {
    let state = stateMap.get(env)
    if (!state) {
      // ^ falsy-cache-lookup
      state = initial(env)
      stateMap.set(env, state)
    }
    return state
  }
}
