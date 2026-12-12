import { readFile, writeFile } from 'node:fs/promises'
// ^ unused-binding
import type { Stats } from 'node:fs'
// ^ unused-binding

type Unused = { a: number }
// ^ unused-binding

export async function copy(from: string) {
  const text = await readFile(from, 'utf8')
  const backup = text
  // ^ unused-binding
  let count = 0
  // ^ unused-binding
  count = 1
  function helper() {
  // ^ unused-binding
    return 1
  }
  return text
}
