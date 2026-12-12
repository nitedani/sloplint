export function label(admin: boolean, name: string) {
  if (admin) {
  // ^ identical-branches
    return name.toUpperCase()
  } else {
    return name.toUpperCase()
  }
}

export const greeting = (morning: boolean, name: string) => (morning ? `hi ${name}` : `hi ${name}`)
// ^ identical-branches

export function price(kind: 'a' | 'b' | 'c', amount: number) {
  let total = amount
  switch (kind) {
    case 'a':
      total = amount * 2
      total += 1
      break
    case 'b':
      total = amount * 3
      break
    case 'c':
      // ^ identical-branches
      total = amount * 2
      total += 1
      break
  }
  return total
}
