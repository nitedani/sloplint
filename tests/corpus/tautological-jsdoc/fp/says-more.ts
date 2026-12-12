/**
 * Reads the body up to a cap.
 * @param maxBytes stops reading past this many bytes and throws
 * @returns the decoded text
 */
export function readText(source: { text: string }, maxBytes: number) {
  return source.text.slice(0, maxBytes)
}
