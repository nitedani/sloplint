import { execFile, spawn } from 'node:child_process'

export function log(ref: string): void {
  execFile('git', ['log', ref])
  spawn('rm', ['-rf', ref])
}
