export class Registry {
  reset() {
    Registry = null
    // ^ immutable-binding-reassignment
  }
}
