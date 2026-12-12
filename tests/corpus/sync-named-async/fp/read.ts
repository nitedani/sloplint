import { readFileSync } from 'node:fs'

export function readConfigSync(path: string) {
  return readFileSync(path, 'utf8')
}
