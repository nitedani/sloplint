const currency = new Intl.NumberFormat('en-US', { style: 'currency', currency: 'USD' })
export function prices(amounts: number[], locales: string[]) {
  const out = amounts.map((amount) => currency.format(amount))
  for (const locale of locales) {
    out.push(new Intl.NumberFormat(locale).format(1))
  }
  return out
}
