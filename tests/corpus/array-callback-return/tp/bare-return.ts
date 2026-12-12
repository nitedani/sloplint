export function seniors(ages: number[]): number[] {
  return ages.filter((age) => {
  // ^ array-callback-return
    if (age < 18) {
      return
    }
    return age > 65
  })
}

export function byName(names: string[]): string[] {
  return names.toSorted((a, b) => {
  // ^ array-callback-return
    a.localeCompare(b)
  })
}
