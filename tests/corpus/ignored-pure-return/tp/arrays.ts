export function newest(dates: number[], label: string): [number[], string] {
  dates.toSorted((a, b) => b - a)
  // ^ ignored-pure-return
  label.replace(/-/g, ' ')
  // ^ ignored-pure-return
  dates.filter((d) => d > 0)
  // ^ ignored-pure-return
  return [dates, label]
}
