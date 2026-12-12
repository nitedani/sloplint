export function total(items) {
  const sum = 0
  for (const item of items) {
    sum += item.price
    // ^ immutable-binding-reassignment
  }
  return sum
}
