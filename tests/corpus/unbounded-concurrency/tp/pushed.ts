import { readFile, readdir } from 'node:fs/promises'
import { join } from 'node:path'

export async function readAll(dir: string): Promise<string[]> {
  const files: string[] = []
  for (const name of await readdir(dir)) files.push(join(dir, name))
  return Promise.all(files.map((file) => readFile(file, 'utf8')))
  // ^ unbounded-concurrency
}

export async function readEach(dir: string): Promise<string[]> {
  const names = await readdir(dir)
  const files = [...names.map((name) => join(dir, name))]
  return Promise.all(files.map((file) => readFile(file, 'utf8')))
  // ^ unbounded-concurrency
}
