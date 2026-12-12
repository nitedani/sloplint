export function collect(groups: number[][][], limit: number): number[] {
  const out: number[] = []
  for (const group of groups) {
    for (const row of group) {
      if (row.length === 0) continue
      for (const cell of row) {
        if (cell > limit) out.push(cell)
      }
    }
  }
  return out
}

export function grade(score: number, curve: boolean): string {
  for (let attempt = 0; attempt < 2; attempt++) {
    if (curve) {
      if (score > 90) {
        return 'A'
      } else if (score > 80) {
        return 'B'
      } else if (score > 70) {
        return 'C'
      } else if (score > 60) {
        return 'D'
      }
    }
  }
  return 'F'
}
