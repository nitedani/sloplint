export class QueryObserver {
  private staleTimeoutId: ReturnType<typeof setTimeout> | undefined

  start(cb: () => void) {
    this.staleTimeoutId = setTimeout(cb, 500)
  }

  clear() {
    if (this.staleTimeoutId) {
      clearInterval(this.staleTimeoutId)
      // ^ mismatched-timer-cleanup
      this.staleTimeoutId = undefined
    }
  }
}

export function stopPoller() {
  const timer = setInterval(() => {}, 1000)
  clearTimeout(timer)
  // ^ mismatched-timer-cleanup
}
