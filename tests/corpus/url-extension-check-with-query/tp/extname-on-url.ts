import path from 'node:path'

export function assetExtension(request: { originalUrl: string }): string {
  return path.extname(request.originalUrl)
  // ^ url-extension-check-with-query
}

export function hrefExtension(href: string): string {
  return path.extname(href)
  // ^ url-extension-check-with-query
}
