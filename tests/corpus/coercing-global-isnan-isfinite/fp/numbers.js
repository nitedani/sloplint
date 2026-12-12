export function invalid(value, text) {
  return isNaN(Number(text)) || isNaN(value) || Number.isNaN(value)
}
