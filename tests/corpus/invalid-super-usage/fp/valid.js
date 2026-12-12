class Base {}

export class Admin extends Base {
  constructor(name) {
    const greet = () => this.name
    super()
    this.name = name
    this.greet = greet
  }
}

export class Wrapped extends Base {
  constructor() {
    return Object.create(Wrapped.prototype)
  }
}
