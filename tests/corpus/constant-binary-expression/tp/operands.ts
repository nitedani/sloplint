export function isText(value: unknown): boolean {
  return typeof value === 'strng'
  // ^ constant-binary-expression
}

export function total(a: number, b: number): number {
  return a + b ?? 0
  // ^ constant-binary-expression
}

export function negated(ready: boolean): boolean {
  return !ready === null
  // ^ constant-binary-expression
}
