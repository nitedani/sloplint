import { readFileSync } from 'node:fs'

const globalObject: { pageContext: unknown } = { pageContext: null }
// ^ module-state

export function withContext<T>(pageContext: unknown, run: () => T): T {
  const previous = globalObject.pageContext
  globalObject.pageContext = pageContext
  try {
    return run()
  } finally {
    globalObject.pageContext = previous
  }
}

export function current() {
  return globalObject.pageContext
}

export function template(path: string) {
  return readFileSync(path, 'utf8')
}
