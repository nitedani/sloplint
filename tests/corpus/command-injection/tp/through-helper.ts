import { execSync } from 'node:child_process'

function sh(command: string): string {
  return execSync(command).toString()
}

export function log(ref: string): string {
  const shown = `git show ${ref}`
  execSync(shown)
  // ^ command-injection
  return sh(`git log ${ref}`)
  // ^ command-injection
}
