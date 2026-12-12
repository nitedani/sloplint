export class Box {
  private stored = 0
  get size(): number {
    return this.stored
  }
  set size(value: number) {
    this.stored = value
  }
}
