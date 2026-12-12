export function sum(values: number[], count: number) {
  let total = 0
  for (let i = 0; i < count; i++) {
    total += values[i] ?? 0
  }
  for (let i = count; i > 0; i--) {
    total += values[i - 1] ?? 0
  }
  return total
}

export function skip(values: number[]) {
  let total = 0
  for (let i = 0; i < values.length; i--) {
    total += values[i] ?? 0
    i += 2
  }
  return total
}
