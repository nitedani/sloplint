interface Item {
  state: string
}
export function summarize(items: Item[]) {
  const waiting = items.filter((i) => i.state === 'awaiting-review')
  // ^ repeated-literal
  const first = items.find((i) => i.state === 'awaiting-review')
  const count = items.filter((i) => i.state !== 'awaiting-review').length
  return { waiting, first, count, label: 'awaiting-review' }
}
export function reset(item: Item) {
  return { ...item, state: 'awaiting-review' }
}
