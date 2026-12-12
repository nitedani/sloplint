export function normalize(name: string): string {
  name.trim()
  // ^ ignored-pure-return
  name.toLowerCase()
  // ^ ignored-pure-return
  return name
}
