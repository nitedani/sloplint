export function exportCsv(rows: string[][]): string {
  return rows.map((row) => row.join(',')).join('\n')
}

export function unsupported(kind: string): never {
  throw new Error(`unsupported kind: ${kind}`)
}

export function noop() {}
