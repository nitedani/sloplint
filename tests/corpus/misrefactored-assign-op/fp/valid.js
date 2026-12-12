export function withTax(total, tax, flags) {
  total += tax
  flags |= flags | 1
  return [total, flags]
}
