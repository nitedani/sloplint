let lastUser: string | undefined
// ^ module-state
const seen = new Set<string>()
// ^ module-state
let total = 0
// ^ module-state

export function getUser(id: string) {
// ^ mutating-query
  lastUser = id
  return id.toUpperCase()
}

export function isKnown(id: string) {
// ^ mutating-query
  seen.add(id)
  return id.length > 0
}

export class Cart {
  items: string[] = []

  findItem(name: string) {
  // ^ mutating-query
    this.items.push(name)
    return name
  }
}

export function hasRows(rows: string[]) {
// ^ mutating-query
  rows.sort()
  // ^ param-mutation
  return rows.length > 0
}

export function computeSum(values: number[]) {
// ^ mutating-query
  values.forEach((value) => {
    total += value
  })
  return total
}

export const report = () => lastUser
