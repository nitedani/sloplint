import { readFileSync } from 'node:fs'

const globalObject: { pageContext: unknown } = { pageContext: null }
// ^ module-state

export function provide(pageContext: unknown) {
  globalObject.pageContext = pageContext
  setTimeout(() => {
  // ^ ambient-state-across-await
    globalObject.pageContext = null
  }, 0)
}

export function current() {
  return globalObject.pageContext
}

export function template(path: string) {
  return readFileSync(path, 'utf8')
}
