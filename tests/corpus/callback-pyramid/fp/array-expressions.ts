export function count(groups: (number[][])[]) {
  return groups.map((group) => group.map((row) => row.filter((value) => value > 0)))
}
