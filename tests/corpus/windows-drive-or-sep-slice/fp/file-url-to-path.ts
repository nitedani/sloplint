import { fileURLToPath } from 'node:url'

export function urlToFsPath(fileUrl: string): string {
  return fileURLToPath(fileUrl)
}
