export function sum(values: number[], count: number) {
  let total = 0
  for (let i = 0; i < count; i--) {
    // ^ invalid-loop-direction
    total += values[i] ?? 0
  }
  return total
}

export function drain(values: number[]) {
  let total = 0
  for (let i = values.length - 1; i >= 0; i++) {
    // ^ invalid-loop-direction
    total += values[i] ?? 0
  }
  return total
}
