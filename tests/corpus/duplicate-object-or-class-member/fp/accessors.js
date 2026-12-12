export const box = {
  w: 0,
  get width() {
    return this.w
  },
  set width(value) {
    this.w = value
  },
}

export class Cart {
  static total() {
    return 0
  }

  total() {
    return 1
  }
}
