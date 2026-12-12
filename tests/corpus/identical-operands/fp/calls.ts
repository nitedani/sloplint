export function jitter(): number {
  return Math.random() - Math.random()
}

export function next(items: number[], i: number): number {
  return items[i++] - items[i++]
}
