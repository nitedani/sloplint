export function summarize(rows: string[][]): string {
  const total = rows.length
  const parts: string[] = []
  for (const row of rows) {
    const width = row.join('').length
    parts.push(`${width}`)
  }
  return `${total}: ${parts.join(',')}`
}

export function retry(attempts: number): number {
  let result = 0
  for (let i = 0; i < attempts; i++) {
    for (let i = 0; i < 2; i++) {
      result += i
    }
  }
  return result
}

export function lastOnly(values: string[]): string {
  const value = values[0] ?? ''
  if (values.length > 1) {
    const value = values[values.length - 1] ?? ''
    // ^ single-use-alias
    return value
  }
  return value
}

export function callbacks(items: number[]): number[] {
  const item = 0
  return items.map((item) => item + 1).concat([item])
}
