export class NotImplementedError extends Error {}

export function exportXml(rows: string[][]): string {
  // ^ stub-implementation
  throw new NotImplementedError(`${rows.length} rows`)
}
