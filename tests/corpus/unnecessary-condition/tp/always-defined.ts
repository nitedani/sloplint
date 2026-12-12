export function greet(name: string) {
  return name ?? 'stranger'
  // ^ unnecessary-condition
}
export function count(items: string[]) {
  return items?.length
  // ^ unnecessary-condition
}
