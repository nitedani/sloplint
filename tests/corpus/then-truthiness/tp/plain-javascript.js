export function isThenable(x) {
  return !!(x && x.then)
  // ^ then-truthiness
}
