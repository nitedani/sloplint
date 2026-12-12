import * as cp from 'child_process'
import { promisify } from 'node:util'

const run = promisify(cp.exec)

export async function remove(path: string): Promise<void> {
  cp.spawn(`rm -rf ${path}`, { shell: true })
  // ^ command-injection
  await run(`ls ${path}`)
  // ^ command-injection
}
