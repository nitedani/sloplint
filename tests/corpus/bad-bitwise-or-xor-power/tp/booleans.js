export function either(a, b) {
  return (a > 1) | (b > 1)
  // ^ bad-bitwise-or-xor-power
}
