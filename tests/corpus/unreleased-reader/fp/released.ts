export async function head(body: ReadableStream<Uint8Array>) {
  const reader = body.getReader()
  try {
    const { value } = await reader.read()
    return value
  } finally {
    reader.releaseLock()
  }
}
export async function both(response: Response) {
  const copy = response.clone()
  const [text, json] = await Promise.all([response.text(), copy.json()])
  // ^ unsafe-any-leak
  return { text, json }
  // ^ unsafe-any-leak
}
