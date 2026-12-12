export function invalid(value: number): boolean {
  return value !== value
  // ^ identical-operands
}
