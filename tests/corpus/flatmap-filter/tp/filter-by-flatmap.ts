export function present(fields: string[], input: Record<string, unknown>) {
  return Object.fromEntries(fields.flatMap((field) => (field in input ? [[field, input[field]]] : [])))
  // ^ flatmap-filter flatmap-filter
}
