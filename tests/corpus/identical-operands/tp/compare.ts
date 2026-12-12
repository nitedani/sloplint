interface Point {
  x: number
  y: number
}

export function same(a: Point, b: Point): boolean {
  return a.x === a.x && a.y === b.y
  // ^ identical-operands
}

export function width(left: number, right: number): number {
  return left - left + right
  // ^ identical-operands
}
