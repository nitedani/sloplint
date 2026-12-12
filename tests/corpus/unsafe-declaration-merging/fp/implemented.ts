export interface Store {
  size: number
  get(key: string): string
}

export class Store {
  size = 0

  get(key: string): string {
    return key
  }
}
