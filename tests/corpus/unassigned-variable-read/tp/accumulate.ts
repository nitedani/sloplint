export function sum(values: number[]) {
  let total
  for (const value of values) {
    total += value
    // ^ unassigned-variable-read
  }
  return total
}
