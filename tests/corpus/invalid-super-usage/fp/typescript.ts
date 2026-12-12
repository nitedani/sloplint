class Base {}

export class Admin extends Base {
  name: string
  constructor(name: string) {
    this.name = name
    super()
  }
}
