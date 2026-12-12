export function dropNegative(input: number[]) {
  const values = [...input]
  for (let i = 0; i < values.length; i++) {
    if ((values[i] ?? 0) < 0) {
      values.splice(i, 1)
      // ^ loop-mutation-index-skip
    }
  }
  return values
}
