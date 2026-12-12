export class Counter {
  readonly #step = 1
  // ^ unused-private-class-member
  count = 0

  increment(): void {
    this.count += 1
  }

  private reset(): void {
    // ^ unused-private-class-member
  }
}
