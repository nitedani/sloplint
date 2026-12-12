export function double(items: number[]) {
  return items.map((x) => x * 2).filter(Boolean)
}
