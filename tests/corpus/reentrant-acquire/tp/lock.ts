let queue: Promise<unknown> = Promise.resolve()
// ^ module-state

export function withLock<T>(work: () => Promise<T>): Promise<T> {
  const run = queue.then(work)
  queue = run.catch(() => undefined)
  return run
}

async function save(value: string) {
  await withLock(async () => value)
}

export function update(value: string) {
  return withLock(async () => {
  // ^ reentrant-acquire
    await save(value)
  })
}
