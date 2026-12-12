export function parse(text: string) {
  if (!text.trim()) {
    throw new Error('the input is empty')
    console.warn('empty input')
    // ^ unreachable-code
  }
  return JSON.parse(text) as unknown
  // ^ type-assertion
  text.trim()
  // ^ ignored-pure-return unreachable-code
}
