export function makeDisposer(signal?: AbortSignal): () => void {
  return () => signal?.throwIfAborted()
}

export function listen(callback: () => void, options?: { signal?: AbortSignal }): () => void {
  if (options?.signal?.aborted) return makeDisposer()
  callback()
  return makeDisposer()
  // ^ missing-abort-propagation
}
