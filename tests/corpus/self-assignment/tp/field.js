export class User {
  constructor(name) {
    this.name = this.name
    // ^ self-assignment
    this.initial = name
  }
}
