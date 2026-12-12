export async function firstChunk(stream: ReadableStream<string>) {
  const reader = stream.getReader()
  return await reader.read()
}
