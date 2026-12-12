export function label(n: number) {
  if (n > 100) return 'huge'
  else if (n > 10) return 'big'
  return 'small'
}

export function both(a: boolean, b: boolean) {
  return a && b
}
