interface Point {
  x: number
  y: number
}

export function same(a: Point, b: Point): boolean {
  return a.x === b.x && a.y === b.y
}

export function nan(): number {
  return 0 / 0
}
