export function withLock(lock: { release(): void }, job: () => void) {
  try {
    job()
  } finally {
    lock.release()
  }
}
