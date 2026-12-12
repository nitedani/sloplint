export function parse(text: string) {
  if (text.length === 0) throw new Error('empty input')
  return text.split(',')
}
