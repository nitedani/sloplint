export function* ids(count) {
// ^ generator-without-yield
  return Array.from({ length: count }, (_, i) => i)
}
