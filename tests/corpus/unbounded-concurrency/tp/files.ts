import { readFile } from 'node:fs/promises'

export async function readAll(paths: string[]): Promise<PromiseSettledResult<string>[]> {
  return Promise.allSettled(paths.map((path) => readFile(path, 'utf8')))
  // ^ unbounded-concurrency
}
