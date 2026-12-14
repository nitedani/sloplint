export async function readBoundedBody(req: AsyncIterable<Uint8Array>): Promise<Uint8Array[]> {
  const chunks: Uint8Array[] = []
  let size = 0
  for await (const chunk of req) {
    size += chunk.byteLength
    if (size > 16 * 1024) return []
    chunks.push(chunk)
  }
  return chunks
}
