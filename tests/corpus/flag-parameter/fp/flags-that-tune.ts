function toCsv(rows: string[]): string {
  return rows.join(',')
}

function toHtml(rows: string[]): string {
  return rows.map((row) => `<td>${row}</td>`).join('')
}

function render(rows: string[], trim: boolean): string {
  const text = toCsv(rows)
  return trim ? text.trim() : text
}

function report(rows: string[], asCsv: boolean): string {
  return asCsv ? toCsv(rows) : toHtml(rows)
}

export function exportReport(rows: string[], asCsv: boolean): string {
  return asCsv ? toCsv(rows) : toHtml(rows)
}

export const trimmed = render(['a'], true)
export const raw = render(['b'], false)
export const onlyCsv = report(['c'], true)
export const againCsv = report(['d'], true)
