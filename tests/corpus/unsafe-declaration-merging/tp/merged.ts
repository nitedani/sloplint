export interface Store {
  // ^ unsafe-declaration-merging
  size: number
  get(key: string): string
}

export class Store {
  get(key: string): string {
    return key
  }
}
