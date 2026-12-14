import path from 'node:path'

export function lastSegment(dir: string, file: string): string | undefined {
  const full = path.join(dir, file)
  return full.split('/').pop()
  // ^ hardcoded-posix-path-split
}
