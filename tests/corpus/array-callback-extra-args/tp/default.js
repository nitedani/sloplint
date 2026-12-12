function round(value, digits = 2) {
  return Number(value.toFixed(digits))
}

export function rounded(values) {
  return values.map(round)
  // ^ array-callback-extra-args
}
