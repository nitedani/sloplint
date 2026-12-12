import { resolve, sep } from 'node:path'

export function assertInside(dir: string, file: string): string {
  const root = resolve(dir)
  const target = resolve(root, file)
  if (!target.startsWith(root + sep)) {
    throw new Error(`${file} is outside ${dir}`)
  }
  return target
}

export function isInside(filePath: string, dirPath: string): boolean {
  const dir = resolve(dirPath)
  if (!filePath.startsWith(dir)) return false
  const next = filePath[dir.length]
  return next === undefined || next === '/'
}
