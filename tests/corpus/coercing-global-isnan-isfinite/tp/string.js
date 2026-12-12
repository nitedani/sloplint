export function isBlank(value) {
  return isNaN(value + '')
  // ^ coercing-global-isnan-isfinite
}
