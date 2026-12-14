export function buildHeadersSafe(callerHeaders: Record<string, string>): Headers {
  const headers = new Headers(callerHeaders)
  if (!headers.has('content-type')) headers.set('content-type', 'application/json')
  return headers
}

export function isJsonRequestSafe(req: Request): boolean {
  const media = req.headers.get('content-type')?.split(';', 1)[0]?.trim().toLowerCase()
  return media === 'application/json'
}
