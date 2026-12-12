export function collect(groups: number[][][], limit: number): number[] {
  const out: number[] = []
  for (const group of groups) {
    for (const row of group) {
      if (row.length > 0) {
        for (const cell of row) {
          if (cell > limit) {
            // ^ deep-nesting
            out.push(cell)
          }
        }
      }
    }
  }
  return out
}
