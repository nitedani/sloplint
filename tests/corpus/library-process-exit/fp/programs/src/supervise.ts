import { fork } from 'node:child_process'
// ^ unused-file

export function supervise(script: string): void {
  const child = fork(script)
  child.on('exit', (code) => process.exit(code ?? 1))
}
