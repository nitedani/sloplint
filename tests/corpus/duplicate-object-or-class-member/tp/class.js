export class Cart {
  total() {
    return 1
  }

  total() {
  // ^ duplicate-object-or-class-member
    return 2
  }
}
