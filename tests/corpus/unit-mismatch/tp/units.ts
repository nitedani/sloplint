function wait(timeoutMs: number) {
  return new Promise((resolve) => setTimeout(resolve, timeoutMs))
}

export function poll(retry: () => void, delaySeconds: number) {
  setTimeout(retry, delaySeconds)
  // ^ unit-mismatch
  return wait(delaySeconds)
  // ^ unit-mismatch
}
