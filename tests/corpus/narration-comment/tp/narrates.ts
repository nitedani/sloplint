export function total(prices: number[]) {
  // This function adds up the prices.
  // ^ narration-comment
  const list: number[] = []
  for (const price of prices) {
    // push the price into the list
    list.push(price) // ^ narration-comment
  }
  return list.reduce((a, b) => a + b, 0)
}
