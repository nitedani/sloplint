class Counter {
  private count = 0
  increment() {
    this.count += 1
    return this.count
  }
}
export function wire(counter: Counter, register: (callback: () => number) => void) {
  register(counter.increment)
  // ^ unbound-method
}
