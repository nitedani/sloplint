export class Box {
  set width(value) {
    return (this.w = value)
    // ^ invalid-constructor-or-setter-return
  }
}
