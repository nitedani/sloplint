export function factorial(n) {
  return n <= 1 ? 1 : n * arguments.callee(n - 1)
  // ^ deprecated-js-construct
}
