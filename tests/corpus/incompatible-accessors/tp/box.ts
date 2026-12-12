export class Box {
  private stored = 0
  get size(): string {
    // ^ incompatible-accessors
    return String(this.stored)
  }
  set size(value: number) {
    this.stored = value
  }
}
