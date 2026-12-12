export function indexes(count) {
  return Array(count).map((_, i) => i)
  // ^ sparse-array-hole
}
