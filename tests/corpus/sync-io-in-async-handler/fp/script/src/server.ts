import { readFileSync } from 'node:fs'

export function handle(path: string) {
  return readFileSync(path, 'utf8')
}
