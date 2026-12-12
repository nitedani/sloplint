function wait(timeoutMs: number) {
  return new Promise((resolve) => setTimeout(resolve, timeoutMs))
}

function upload(maxBytes: number, timeoutMs: number) {
  return [maxBytes, timeoutMs]
}

export function poll(retry: () => void, delayMs: number, sizeBytes: number, retries: number) {
// ^ too-many-positional stringly-typed-params
  setTimeout(retry, delayMs)
  return [wait(delayMs * retries), upload(sizeBytes, delayMs)]
}
