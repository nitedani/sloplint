const waiting: Array<() => void> = []
// ^ module-state

export function next() {
  return new Promise<void>((resolve) => {
    waiting.push(resolve)
  })
}

export function never() {
  return new Promise<void>(() => {})
}

export function wake() {
  waiting.shift()?.()
}
