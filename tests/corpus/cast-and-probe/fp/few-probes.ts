export function describe(part: unknown) {
  const record = part as Record<string, unknown>
  // ^ unsafe-type-assertion
  return [record.type, record.name, record.id, record.size]
}

export function typed(part: { type: string; name: string; id: string; size: number; tags: string[] }) {
  const copy = part as { type: string; name: string; id: string; size: number; tags: string[] }
  // ^ single-use-alias type-assertion unnecessary-type-assertion
  return copy
}
