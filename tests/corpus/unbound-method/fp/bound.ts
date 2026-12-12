class Counter {
  private count = 0
  increment = () => {
    this.count += 1
    return this.count
  }
  reset() {
    this.count = 0
  }
}
export function wire(counter: Counter, register: (callback: () => void) => void) {
  register(counter.increment)
  register(() => counter.reset())
}
