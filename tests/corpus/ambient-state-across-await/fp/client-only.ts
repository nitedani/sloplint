const globalObject: { pageContext: unknown } = { pageContext: null }
// ^ module-state

export function provide(pageContext: unknown) {
  globalObject.pageContext = pageContext
  setTimeout(() => {
    globalObject.pageContext = null
  }, 0)
}

export function current() {
  return globalObject.pageContext
}
