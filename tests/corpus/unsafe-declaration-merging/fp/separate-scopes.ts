export class Store {
  get(key: string): string {
    return key
  }
}

export function open(): { size: number } {
  interface Store {
    size: number
  }
  const store: Store = { size: 1 }
  return store
}
