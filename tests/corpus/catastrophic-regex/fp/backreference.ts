const DOUBLED = /^(\w+)\1+$/
const OPTIONAL = /^(ab)?c*$/

export function doubled(text: string): boolean {
  return DOUBLED.test(text) || OPTIONAL.test(text)
}
