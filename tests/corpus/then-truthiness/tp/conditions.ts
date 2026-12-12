export function isThenable(x: any) {
  // ^ any-type
  if (x.then) return true
  // ^ then-truthiness
  if (x && x.then) return true
  // ^ then-truthiness
  return !!x?.then
  // ^ then-truthiness
}
