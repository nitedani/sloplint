export function isThenable(x: any) {
  if (x.then) return true
  // ^ then-truthiness
  if (x && x.then) return true
  // ^ then-truthiness
  return !!x?.then
  // ^ then-truthiness
}
