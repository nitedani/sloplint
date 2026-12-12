export function fragment() {
  const hash = location.hash
  const at = hash.indexOf('#')
  return at === -1 ? '' : hash.slice(at + 1)
}

export function first() {
  return location.hash.split('#')[0]
}

export function rest() {
  const [head, ...tail] = location.pathname.split('/')
  return [head, tail.join('/')]
}

export function own(text: string) {
  return 'a#b'.split('#')[1] + text
}

export function limited() {
  return location.search.split('?', 2)[1]
}
