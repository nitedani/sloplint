export function describe(value: number | undefined): string {
  let text = ''
  if (value === undefined) {
    // ^ else-after-exit
    return 'missing'
  } else {
    const rounded = Math.round(value)
    text = `about ${rounded}`
  }
  return text
}

export function sum(values: number[]): number {
  let total = 0
  for (const value of values) {
    if (Number.isNaN(value)) {
      // ^ else-after-exit
      continue
    } else {
      const doubled = value * 2
      total += doubled
    }
  }
  return total
}
