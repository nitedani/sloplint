export function buildHeaders(callerHeaders: Record<string, string>): Record<string, string> {
  return { 'content-type': 'application/json', ...callerHeaders }
  // ^ http-header-case-or-media-type
}

export function isJsonRequest(req: Request): boolean {
  return req.headers.get('content-type') === 'application/json'
  // ^ http-header-case-or-media-type
}
