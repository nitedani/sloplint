export function words(text: string): string[] {
  const word = /\w*/g
  const found: string[] = []
  let match: RegExpExecArray | null
  while ((match = word.exec(text)) !== null) {
    // ^ stateful-regex-lastindex
    found.push(match[0])
  }
  return found
}
