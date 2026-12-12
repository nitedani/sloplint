function toCsv(rows: string[]): string {
  return rows.join(',')
}

function toHtml(rows: string[]): string {
  return rows.map((row) => `<td>${row}</td>`).join('')
}

function exportReport(
  rows: string[],
  asCsv: boolean,
  // ^ flag-parameter
): string {
  return asCsv ? toCsv(rows) : toHtml(rows)
}

export const csv = exportReport(['a'], true)
export const html = exportReport(['b'], false)
