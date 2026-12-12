export function dropNegative(input: number[]) {
  const values = [...input]
  for (let i = 0; i < values.length; i++) {
    if ((values[i] ?? 0) < 0) {
      values.splice(i, 1)
      i--
    }
  }
  return values
}

export function dropFirstNegative(input: number[]) {
  const values = [...input]
  for (let i = 0; i < values.length; i++) {
    if ((values[i] ?? 0) < 0) {
      values.splice(i, 1)
      break
    }
  }
  return values
}

export function dropBackwards(input: number[]) {
  const values = [...input]
  for (let i = values.length - 1; i >= 0; i--) {
    if ((values[i] ?? 0) < 0) values.splice(i, 1)
  }
  return values
}
