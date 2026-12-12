export function tryParse(text: string): unknown {
  if (text === '') throw new Error('nothing to parse')
  // ^ try-named-throws
  return JSON.parse(text)
}
