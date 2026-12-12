export function countdown(n: number): number {
  return countdown(n - 1) + 1
  // ^ unconditional-recursion
}
