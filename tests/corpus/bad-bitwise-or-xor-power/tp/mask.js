export function hasWrite(flags) {
  return (flags & 4) === 8
  // ^ bad-bitwise-or-xor-power
}
