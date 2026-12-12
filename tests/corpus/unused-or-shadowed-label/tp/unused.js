export function first(rows) {
  scan: for (const row of rows) {
  // ^ unused-or-shadowed-label
    if (row) return row
  }
  return null
}
