export function label(count: number): string {
  let noun: string
  // ^ early-let-mutation
  if (count === 1) {
    noun = 'item'
  } else {
    noun = 'items'
  }
  return `${count} ${noun}`
}
