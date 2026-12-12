let queue: Promise<unknown> = Promise.resolve()
// ^ module-state

export function withLock<T>(work: () => Promise<T>): Promise<T> {
  const run = queue.then(work)
  queue = run.catch(() => undefined)
  return run
}

async function write(value: string) {
  await Promise.resolve(value)
}

export function update(value: string) {
  return withLock(async () => {
    await write(value)
  })
}
