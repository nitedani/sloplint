class Base {}

export class Admin extends Base {
  constructor(name) {
  // ^ invalid-super-usage
    Object.assign(Base, { name })
  }
}
