export function total(items: { price: number }[]): number {
  const sum = 0
  for (const item of items) {
    sum += item.price
  }
  return sum
}
