export function toD(a?: string, b?: string, c?: string) {
  return {
    ...(a !== undefined ? { a } : {}),
    ...(b !== undefined ? { b } : {}),
    ...(c !== undefined ? { c } : {}),
  }
}
