export function addItem(orig: { name: string; items: string[] }, item: string): { name: string; items: string[] } {
  const copy = { ...orig }
  copy.items.push(item)
  // ^ shallow-clone-nested-mutable
  return copy
}
