export function mergeIntoNullProto(raw: string): unknown {
  const parsed: unknown = JSON.parse(raw)
  return Object.assign(Object.create(null), parsed)
}
