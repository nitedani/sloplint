export function combinePatterns(reA: RegExp, reB: RegExp, input: string): boolean {
  const combined = new RegExp(`^(?:${reA.source}|${reB.source})$`)
  return combined.test(input)
}
