export function high(value) {
  return value << 32
  // ^ bad-bitwise-or-xor-power
}
