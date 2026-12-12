export function wait(ms: number, ready: () => Promise<void>): Promise<void> {
  return new Promise(async function (resolve) {
  // ^ async-promise-executor
    await ready()
    setTimeout(resolve, ms)
  })
}
