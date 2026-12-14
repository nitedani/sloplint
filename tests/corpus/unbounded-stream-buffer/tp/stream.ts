export async function readBody(req: AsyncIterable<Uint8Array>): Promise<Uint8Array[]> {
  const chunks: Uint8Array[] = []
  for await (const chunk of req) {
    // ^ unbounded-stream-buffer
    chunks.push(chunk)
  }
  return chunks
}
