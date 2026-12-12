import { readFileSync } from 'node:fs'

export async function release(path: string, publish: (text: string) => Promise<void>) {
  await publish('start')
  return readFileSync(path, 'utf8')
}
