export function withTax(total, tax) {
  total += total + tax
  // ^ misrefactored-assign-op
  return total
}
