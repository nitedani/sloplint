export function toB(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a != null ? { a: a } : {}),
    ...(b != null ? { b: b } : {}),
    ...(c != null ? { c: c } : {}),
    ...(d != null ? { d: d } : {}),
    ...(e != null ? { e: e } : {}),
  }
}
