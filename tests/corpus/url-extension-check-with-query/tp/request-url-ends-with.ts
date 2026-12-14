export function isMarkdownRequest(req: { url: string }): boolean {
  return req.url.endsWith('.md')
  // ^ url-extension-check-with-query
}

export function isScriptUrl(rawUrl: string): boolean {
  return rawUrl.endsWith('.js')
  // ^ url-extension-check-with-query
}
