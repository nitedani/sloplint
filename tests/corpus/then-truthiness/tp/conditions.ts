export function isThenable(x: any) {
  // ^ any-type hotspot-function
  if (x.then) return true
  // ^ then-truthiness unsafe-any-leak
  if (x && x.then) return true
  // ^ then-truthiness unsafe-any-leak optional-chain-opportunity
  return !!x?.then
  // ^ then-truthiness unsafe-any-leak
}
