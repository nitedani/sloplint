export class Box {
  set width(value) {
    if (value < 0) return
    this.w = value
  }
}

export class Tracked {
  constructor(target) {
    return new Proxy(target, {})
  }
}
