export function line(values: number[], format: (a: string, b: string, c: string) => string) {
  return values.join(format(String(values[0]), 'x', 'y'))
  // ^ nested-call-chain
}
