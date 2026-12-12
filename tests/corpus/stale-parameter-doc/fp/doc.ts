/**
 * Adds two numbers.
 * @param a the first
 * @param b the second
 * @param options.round whether to round
 */
export function add(a: number, b: number, options: { round: boolean }) {
  return options.round ? Math.round(a + b) : a + b
}
