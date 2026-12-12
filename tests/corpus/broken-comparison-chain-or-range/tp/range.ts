export function isTeen(age: number): boolean {
  return age > 19 && age < 13
  // ^ broken-comparison-chain-or-range
}
