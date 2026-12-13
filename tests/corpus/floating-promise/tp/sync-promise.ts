function total(items: number[]): Promise<number> {
  return Promise.resolve(items.reduce((sum, item) => sum + item, 0))
}

export function report(items: number[]): void {
  total(items)
  // ^ floating-promise
}
