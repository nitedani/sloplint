export function firstPositive(values: number[]) {
  for (let i = 0; i < values.length; i++) {
    // ^ single-iteration-loop
    if ((values[i] ?? 0) > 0) return i
    return -1
  }
  return -1
}
