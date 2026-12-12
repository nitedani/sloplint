export function normalize(name: string, dates: number[]): [string, number[]] {
  const clean = name.trim().toLowerCase()
  dates.sort((a, b) => a - b)
  dates.reverse()
  return [clean, dates.slice(1)]
}
