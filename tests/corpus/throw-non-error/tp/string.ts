export function parse(text: string) {
  if (text.length === 0) throw 'empty input'
  // ^ throw-non-error
  return text.split(',')
}
