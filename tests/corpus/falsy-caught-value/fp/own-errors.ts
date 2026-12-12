export function check(value: number) {
  let failure: Error | undefined
  try {
    if (value < 0) throw new Error('negative')
  } catch (e) {
    failure = e instanceof Error ? e : new Error(String(e))
  }
  if (failure) {
    return failure.message
  }
  return 'ok'
}
