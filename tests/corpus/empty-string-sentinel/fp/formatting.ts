export function formatName(name: string | undefined) {
  if (!name) return ''
  // ^ boolean-coercion-trap
  return name.trim()
}
export function label(count: number) {
  if (count === 0) return ''
  return `${count} items`
}
