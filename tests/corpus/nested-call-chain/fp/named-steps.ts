export function line(values: number[], format: (a: string, b: string, c: string) => string) {
  const separator = format(String(values[0]), 'x', 'y')
  return values.join(separator)
}
export function clamp(value: number) {
  return String(Math.max(value, 0, 1))
}
