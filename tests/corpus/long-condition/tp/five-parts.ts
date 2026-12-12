export function ready(s: { a: boolean; b: boolean; c: boolean; d: boolean; e: boolean }) {
  if (s.a && s.b && (s.c || s.d) && s.e) {
    // ^ long-condition
    return 1
  }
  return 0
}
