export class Cart {
  total(): number
  total(rounded: boolean): number
  total(rounded?: boolean): number {
    return rounded ? 1 : 0
  }
}

export const config = {
  retries: 3,
  retries: 5,
}
