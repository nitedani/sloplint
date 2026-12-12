/**
 * // ^ tautological-jsdoc
 * Reads the body.
 * @param reader the reader
 * @param maxBytes the max bytes
 */
export function readBody(reader: { read(): string }, maxBytes: number) {
  return reader.read().slice(0, maxBytes)
}
/** @returns the bytes */
// ^ tautological-jsdoc
export function getBytes(source: { bytes: Uint8Array }) {
  return source.bytes
}
