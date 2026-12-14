export function mergeJson(target: Record<string, unknown>, raw: string): Record<string, unknown> {
  const parsed: unknown = JSON.parse(raw)
  Object.assign(target, parsed)
  // ^ object-assign-proto-hijack
  return target
}
