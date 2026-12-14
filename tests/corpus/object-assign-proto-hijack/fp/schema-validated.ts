interface HttpRequest {
  body: Record<string, unknown>
}

interface Schema {
  parse(input: unknown): Record<string, unknown>
}

export function applyValidatedPatch(req: HttpRequest, schema: Schema): Record<string, unknown> {
  const settings: Record<string, unknown> = { theme: 'light' }
  const validated = schema.parse(req.body)
  Object.assign(settings, validated)
  return settings
}
