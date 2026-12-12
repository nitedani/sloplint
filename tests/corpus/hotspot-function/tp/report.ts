export function report(kind: string, count: number, log: (a: string, b: boolean, c: boolean) => void) {
// ^ hotspot-function
  if (kind == 'a') log(kind, true, false)
  // ^ loose-equality boolean-positional-args
  if (count != 3) log(kind, false, true)
  // ^ loose-equality boolean-positional-args
  return count > 1 ? (count > 2 ? 'many' : 'two') : 'one'
  // ^ nested-ternary
}
