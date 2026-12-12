import { globSync } from 'node:fs'

export function sources(dir: string): string[] {
  return globSync(`${dir}/**/*.ts`)
}
