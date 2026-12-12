export function toAsyncIterable(stream: ReadableStream<unknown>): AsyncIterableIterator<unknown> {
  const reader = stream.getReader()
  const iterator: AsyncIterableIterator<unknown> = {
    next: () => reader.read(),
    async return(value?: unknown) {
      await reader.cancel()
      return { done: true, value }
    },
    [Symbol.asyncIterator]: () => iterator,
  }
  return iterator
}
