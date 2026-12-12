export function report(rows: string[][], separator: string) {
  function line(cells: string[]) {
    const trimmed = cells.map((c) => c.trim())
    const joined = trimmed.join(separator)
    const ended = `${joined};`
    return ended.toUpperCase()
  }
  return rows.map(line)
}
