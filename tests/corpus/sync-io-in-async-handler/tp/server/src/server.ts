import { readFileSync } from 'node:fs'

export async function handle(path: string, ready: () => Promise<void>) {
  await ready()
  return readFileSync(path, 'utf8')
  // ^ sync-io-in-async-handler
}
