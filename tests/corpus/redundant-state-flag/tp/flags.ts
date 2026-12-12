export function load(read: () => string[]) {
  let items: string[] = []
  let isItemsEmpty = true
  items = read()
  isItemsEmpty = items.length === 0
  // ^ redundant-state-flag
  return { items, isItemsEmpty }
}
