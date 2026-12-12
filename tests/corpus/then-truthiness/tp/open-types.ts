export function settle<T>(value: T | Promise<T>, raw: unknown, plain: object) {
  if (value.then) return 1
  // ^ then-truthiness
  const r: any = raw
  if (r.then) return 2
  // ^ then-truthiness
  return plain && plain.then ? 3 : 4
  // ^ then-truthiness
}
