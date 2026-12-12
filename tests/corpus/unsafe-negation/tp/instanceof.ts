export function notError(value: unknown): boolean {
  return !value instanceof Error
  // ^ unsafe-negation
}
