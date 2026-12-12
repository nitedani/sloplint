export function report(rows: string[][]) {
  function line(cells: string[]) {
  // ^ hoistable-inner-function
    const trimmed = cells.map((c) => c.trim())
    const joined = trimmed.join(', ')
    const ended = `${joined};`
    return ended.toUpperCase()
  }
  return rows.map(line)
}
