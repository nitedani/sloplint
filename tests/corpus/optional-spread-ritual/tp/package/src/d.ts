export function toD(a?: string, b?: string, c?: string) {
// ^ too-many-positional
  return {
    ...(a !== undefined ? { a } : {}),
    ...(b !== undefined ? { b } : {}),
    ...(c !== undefined ? { c } : {}),
  }
}
