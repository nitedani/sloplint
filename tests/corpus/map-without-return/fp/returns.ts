export function prices(items: { price: number }[], save: (price: number) => Promise<void>) {
  const doubled = items.map((item) => {
    if (item.price > 10) return item.price
    return item.price * 2
  })
  const saved = Promise.all(items.map(async (item) => {
    await save(item.price)
  }))
  items.forEach((item) => {
    item.price.toFixed(2)
  })
  return [doubled, saved, items.map((item) => item.price)]
}
