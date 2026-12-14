import { RunnableDevEnvironment } from 'vite'

export function checkRunnable(env: unknown): boolean {
  return env instanceof RunnableDevEnvironment
  // ^ dual-package-instanceof
}
