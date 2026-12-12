import { exec, execSync } from 'node:child_process'

export function log(ref: string, done: (out: string) => void): string {
  exec(`git log ${ref}`, (_error, stdout) => done(stdout))
  // ^ command-injection
  return execSync('git show ' + ref).toString()
  // ^ command-injection
}
