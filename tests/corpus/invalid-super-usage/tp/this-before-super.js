class Base {}

export class Admin extends Base {
  constructor(name) {
    this.name = name
    // ^ invalid-super-usage
    super()
  }
}
