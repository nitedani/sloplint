export function label(count: number): string {
  let noun = 'items'
  if (count === 1) noun = 'item'
  return `${count} ${noun}`
}

export async function load(cached: string | undefined, fetchIt: () => Promise<string>): Promise<string> {
  let text: string
  if (cached) {
  // ^ boolean-coercion-trap
    text = cached
  } else {
    text = await fetchIt()
  }
  return text
}

export function total(values: number[], fast: boolean): number {
  let sum: number
  if (fast) {
    sum = 0
  } else {
    sum = values.length
  }
  for (const value of values) sum += value
  return sum
}

export function grow(width: number, wide: boolean): number {
  let size: number
  if (wide) {
    size = width * 2
  } else {
    size = width
  }
  const done = () => size
  return done()
}
