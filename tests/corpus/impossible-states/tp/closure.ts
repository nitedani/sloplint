export function deferred<T>(): { promise: Promise<T>; settle: (value: T) => void; fail: (error: Error) => void } {
  // ^ impossible-states
  let settle: ((value: T) => void) | undefined
  let fail: ((error: Error) => void) | undefined
  const promise = new Promise<T>((resolve, reject) => {
    settle = (value) => resolve(value)
    fail = (error) => reject(error)
  })
  return { promise, settle: (value) => settle?.(value), fail: (error) => fail?.(error) }
}
