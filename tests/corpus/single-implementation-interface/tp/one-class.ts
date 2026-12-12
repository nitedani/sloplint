interface Store {
// ^ single-implementation-interface
  get(key: string): string | undefined
}

class MemoryStore implements Store {
  private values = new Map<string, string>()
  // ^ mutable-private-field

  get(key: string) {
    return this.values.get(key)
  }
}

abstract class Shape {
// ^ single-implementation-interface
  abstract area(): number
}

class Square extends Shape {
  constructor(private side: number) {
  // ^ mutable-private-field
    super()
  }

  area() {
    return this.side ** 2
  }
}

export const store = new MemoryStore()
export const square = new Square(2)
