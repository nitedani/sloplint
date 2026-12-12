export function summarize(rows: string[][]): string {
  const total = rows.length
  const parts: string[] = [`${total}`]
  for (const row of rows) {
    if (row.length > 0) {
      const total = row.join('').length
      // ^ variable-shadowing
      parts.push(`${total}`)
    }
  }
  return `${total}: ${parts.join(',')}`
}
