export function check(value, values) {
  return Number.isNaN(value) || Object.is(value, -0) || values.includes(NaN)
}
