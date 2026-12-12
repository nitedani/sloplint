export function missing(a: unknown) {
  return a == null || typeof a == 'undefined' || a != undefined
  // ^ unnecessary-condition
}
