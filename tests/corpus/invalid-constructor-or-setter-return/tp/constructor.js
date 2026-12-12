export class Counter {
  constructor(start) {
    this.count = start
    return 0
    // ^ invalid-constructor-or-setter-return
  }
}
