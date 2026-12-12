export function toB(a?: string, b?: string) {
  return {
    ...(a != null ? { a: a } : {}),
    ...(b != null ? { b: b } : {}),
  }
}
