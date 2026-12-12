export function missing(key: string, table: Record<string, number>): boolean {
  return !key in table
  // ^ unsafe-negation
}
