import { execSync } from 'node:child_process'

const VERSION = /v(\d+)/

export function version(name: string): string | undefined {
  const match = VERSION.exec(`v${name}`)
  execSync('git status')
  return match?.[1]
}
