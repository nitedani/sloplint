export function both(first, second) {
  return Promise.all(first, second)
  // ^ invalid-promise-combinator-args
}
