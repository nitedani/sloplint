export function copy(items: number[]) {
  return items.map((x) => x)
  // ^ identity-mapper
}
