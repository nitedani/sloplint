interface HttpRequest {
  body: Record<string, unknown>
}

export function applyPatch(req: HttpRequest): Record<string, unknown> {
  const settings: Record<string, unknown> = { theme: 'light' }
  Object.assign(settings, req.body)
  // ^ object-assign-proto-hijack
  return settings
}
