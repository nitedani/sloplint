interface Store {
  get(key: string): string | undefined
}

class MemoryStore implements Store {
  private values = new Map<string, string>()
  // ^ mutable-private-field

  get(key: string) {
    return this.values.get(key)
  }
}

class EmptyStore implements Store {
  get() {
    return undefined
  }
}

export const stores = [new MemoryStore(), new EmptyStore()]
