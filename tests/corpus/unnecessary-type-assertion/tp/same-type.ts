export function length(text: string) {
  const same = text as string
  // ^ type-assertion unnecessary-type-assertion
  return same.length
}
export function upper(text: string) {
  return text!.toUpperCase()
  // ^ non-null-assertion unnecessary-type-assertion
}
