export function position(values: number[]): number {
  return values.indexOf(NaN)
  // ^ invalid-nan-or-neg-zero-check
}
