import path from 'node:path'

export function isMarkdownParsed(req: { url: string }): boolean {
  const pathname = new URL(req.url, 'http://localhost').pathname
  return pathname.endsWith('.md')
}

export function assetExtStripped(req: { url: string }): string {
  const clean = req.url.split('?')[0] ?? ''
  return path.extname(clean)
}
