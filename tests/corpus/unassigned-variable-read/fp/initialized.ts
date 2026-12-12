export function sum(values: number[]) {
  let total = 0
  for (const value of values) {
    total += value
  }
  return total
}

export function lastPositive(values: number[]) {
  let found: number | undefined
  for (const value of values) {
    if (value > 0) found = value
  }
  return found
}
