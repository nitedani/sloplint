export function describe(part: unknown) {
// ^ cast-and-probe hotspot-function
  const record = part as Record<string, unknown>
  // ^ unsafe-type-assertion
  const kind = record.type
  const name = record['name']
  const id = (part as Record<string, any>).id
  // ^ any-type unsafe-any-leak unsafe-type-assertion
  const size = (part as { size: number }).size
  // ^ unsafe-type-assertion
  const tags = record.tags
  return [kind, name, id, size, tags]
  // ^ unsafe-any-leak
}
