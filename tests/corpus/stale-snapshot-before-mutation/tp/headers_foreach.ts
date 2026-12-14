export function buildHeaders(ctx: { headersResponse?: Headers }, statusCode: number) {
  const headers: [string, string][] = []
  const headersResponse = ctx.headersResponse ?? new Headers()
  headersResponse.forEach((value, key) => {
  // ^ stale-snapshot-before-mutation
    headers.push([key, value])
  })
  if (statusCode >= 500) {
    headersResponse.set('Cache-Control', 'no-store, max-age=0')
  }
  return headers
}
