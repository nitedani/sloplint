export function firstPositive(values: number[]) {
  for (let i = 0; i < values.length; i++) {
    if ((values[i] ?? 0) > 0) return i
  }
  return -1
}

export function head(values: number[]) {
  for (const value of values) {
    return value
  }
  return undefined
}

export function retry(attempt: () => boolean) {
  for (let i = 0; i < 3; i++) {
    if (attempt()) return true
    continue
  }
  return false
}
