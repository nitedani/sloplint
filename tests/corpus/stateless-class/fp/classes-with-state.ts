class Counter {
  count = 0
  increment(): number {
    this.count += 1
    return this.count
  }
}

export class Paths {
  static join(a: string, b: string): string {
    return `${a}/${b}`
  }
}

class Registry {
  static items: string[] = []
  static add(item: string): void {
    Registry.items.push(item)
  }
}

class Base {
  name(): string {
    return 'base'
  }
}
class Child extends Base {
  static make(): Child {
    return new Child()
  }
}

const counter = new Counter()
export const first = counter.increment()
export const registry = Registry
export const child = Child.make()
