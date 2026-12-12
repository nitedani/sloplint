export function first(rows: string[]): string | null {
  scan: for (const row of rows) {
    if (row) return row
  }
  return null
}
