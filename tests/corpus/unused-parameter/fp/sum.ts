function sum(a: number, _b: number) {
  return a
}

export function api(a: number, version: number) {
  return a
}

export const total = sum(1, 2) + [1, 2].map((value, index) => index).length
