export function label(n: number) {
  if (n > 10) return 'big'
  else if (n > 10) return 'huge'
  // ^ repeated-condition
  return 'small'
}

export function both(a: boolean, b: boolean) {
  return a && b && a
  // ^ repeated-condition
}
