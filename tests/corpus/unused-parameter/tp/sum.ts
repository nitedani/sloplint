function sum(a: number, b: number, unused: number) {
// ^ unused-parameter
  return a + b
}

export const total = sum(1, 2, 3)
