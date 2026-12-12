export function sign(n: number): string {
  if (n === 0) {
    return 'zero'
  } else if (n === 1) {
    return 'one'
  } else if (n === 2) {
    return 'two'
  }
  return 'many'
}
