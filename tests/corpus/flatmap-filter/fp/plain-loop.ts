export function lengths(groups: string[][]) {
  return groups.flatMap((group) => group.map((item) => item.length))
}
export function present(fields: string[], input: Record<string, unknown>) {
  const out: Record<string, unknown> = {}
  for (const field of fields) {
    if (field in input) out[field] = input[field]
  }
  return out
}
