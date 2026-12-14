export function buildHeadersOrdered(ctx: { headersResponse?: Headers }, statusCode: number) {
  const headersResponse = ctx.headersResponse ?? new Headers()
  if (statusCode >= 500) {
    headersResponse.set('Cache-Control', 'no-store, max-age=0')
  }
  const headers: [string, string][] = []
  headersResponse.forEach((value, key) => {
    headers.push([key, value])
  })
  return headers
}
