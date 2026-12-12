export function prices(amounts: number[]) {
  const out: string[] = []
  for (const amount of amounts) {
    const format = new Intl.NumberFormat('en-US', { style: 'currency', currency: 'USD' })
    // ^ hot-path-allocation
    out.push(format.format(amount))
  }
  return out
}
export function countWords(text: string[]) {
  let i = 0
  let kept = 0
  while (i < text.length) {
    if (!new Set(['a', 'an', 'the']).has(text[i] ?? 'a')) kept++
    // ^ hot-path-allocation
    i++
  }
  return kept
}
