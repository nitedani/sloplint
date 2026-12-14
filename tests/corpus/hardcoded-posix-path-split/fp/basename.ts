import path from 'node:path'

export function lastSegmentSafe(dir: string, file: string): string {
  const full = path.join(dir, file)
  return path.basename(full)
}
