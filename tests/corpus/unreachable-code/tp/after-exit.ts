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

export function count(items: string[]) {
  return items.length
  // TODO: count only the visible ones https://github.com/acme/app/issues/14
  console.warn('counted')
  // ^ unreachable-code
}

export function off(items: string[]) {
  return
  console.warn(items)
  // ^ unreachable-code
}
