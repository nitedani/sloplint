export function countUp(limit: number) {
  let i = 0
  let steps = 0
  while (i < limit) {
    // ^ unmodified-loop-condition
    steps += 1
  }
  return steps
}
