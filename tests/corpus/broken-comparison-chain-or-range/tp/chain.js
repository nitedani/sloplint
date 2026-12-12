export function inRange(low, value, high) {
  return low < value < high
  // ^ broken-comparison-chain-or-range
}
