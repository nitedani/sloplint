export function find(items: string[], wanted: string) {
  // ^ inconsistent-return
  for (const item of items) {
    if (item === wanted) return item
  }
}
