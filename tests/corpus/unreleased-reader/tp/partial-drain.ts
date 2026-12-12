export async function drain(stream: ReadableStream<string>) {
  const reader = stream.getReader()
  // ^ unreleased-reader
  while (true) {
    const { done, value } = await reader.read()
    if (done) break
    if (value === 'end') break
  }
}
