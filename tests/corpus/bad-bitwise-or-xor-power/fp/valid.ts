export function bits(a: number, b: number, flags: number): number[] {
  return [a ^ b, 2 ** 10, a << 31, (flags & 4) === 4 ? 1 : 0]
}
