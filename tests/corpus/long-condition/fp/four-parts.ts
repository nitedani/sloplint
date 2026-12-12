export function ready(s: { a: boolean; b: boolean; c: boolean; d: boolean; x?: boolean }) {
  if ((s.x ?? s.a) && s.b && s.c && s.d) {
    return 1
  }
  return 0
}
