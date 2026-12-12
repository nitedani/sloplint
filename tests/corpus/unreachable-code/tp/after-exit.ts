export function parse(text: string) {
// ^ hotspot-function
  if (!text.trim()) {
  // ^ boolean-coercion-trap
    throw new Error('the input is empty')
    console.warn('empty input')
    // ^ unreachable-code
  }
  return JSON.parse(text) as unknown
  // ^ type-assertion
  text.trim()
  // ^ unreachable-code
}
