export function parse(text: string, kind: 'a' | 'b') {
  switch (kind) {
    case 'a':
      return clean(text)
      break
    case 'b':
      return text
  }
  return text

  function clean(value: string) {
    return value.trim()
  }

  type Unused = string
  // ^ unused-binding
}
