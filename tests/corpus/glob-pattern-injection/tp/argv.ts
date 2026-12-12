import { globSync } from 'node:fs'

export function listed(): string[] {
  return globSync(process.argv[2] ?? '')
  // ^ glob-pattern-injection
}
