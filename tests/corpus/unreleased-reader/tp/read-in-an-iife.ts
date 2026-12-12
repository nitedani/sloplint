export async function head(body: ReadableStream<Uint8Array>) {
  const reader = body.getReader()
  // ^ unreleased-reader
  const { value } = await (async () => reader.read())()
  return value
}
