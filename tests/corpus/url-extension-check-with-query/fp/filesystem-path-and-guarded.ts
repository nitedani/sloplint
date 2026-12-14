import path from 'node:path'

export function isTypeScriptFile(filePath: string): boolean {
  return filePath.endsWith('.ts') || path.extname(filePath) === '.tsx'
}

export function isPlainJsonUrl(url: string): boolean {
  if (url.includes('?')) return false
  return url.endsWith('.json')
}
