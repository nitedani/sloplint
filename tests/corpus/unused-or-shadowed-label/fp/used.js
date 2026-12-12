export function first(rows) {
  scan: for (const row of rows) {
    for (const cell of row) {
      if (cell) break scan
    }
  }
  return rows
}

export const make = () => ({ value: 1 })
