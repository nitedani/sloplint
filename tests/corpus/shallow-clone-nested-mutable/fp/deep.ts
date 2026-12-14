export function addItemSafe(orig: { name: string; items: string[] }, item: string): { name: string; items: string[] } {
  const copy = { ...orig, items: [...orig.items] }
  copy.items.push(item)
  return copy
}
