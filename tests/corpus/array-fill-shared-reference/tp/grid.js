export function grid(size) {
  const rows = new Array(size).fill([])
  // ^ array-fill-shared-reference
  rows[0].push(1)
  return rows
}
