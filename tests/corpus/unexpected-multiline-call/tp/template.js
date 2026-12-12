export function tag(format) {
  const text = format
  `hello`
  // ^ unexpected-multiline-call
  return [text, format]
}
