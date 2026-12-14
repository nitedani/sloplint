import { join } from 'node:path'

export function leafName(dir: string, file: string): string | undefined {
  return join(dir, file).split('/').pop()
  // ^ windows-drive-or-sep-slice
}
