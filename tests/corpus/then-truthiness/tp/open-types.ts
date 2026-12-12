export function settle<T>(value: T | Promise<T>, raw: unknown, plain: object) {
// ^ hotspot-function
  if (value.then) return 1
  // ^ then-truthiness
  const r: any = raw
  // ^ any-type
  if (r.then) return 2
  // ^ then-truthiness unsafe-any-leak
  return plain && plain.then ? 3 : 4
  // ^ then-truthiness unnecessary-condition optional-chain-opportunity boolean-coercion-trap
}
