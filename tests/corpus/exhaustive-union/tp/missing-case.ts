export type Shape = { kind: 'circle'; radius: number } | { kind: 'square'; side: number } | { kind: 'line' }
export function area(shape: Shape): number {
  switch (shape.kind) {
  // ^ exhaustive-union
    case 'circle':
      return Math.PI * shape.radius ** 2
    case 'square':
      return shape.side ** 2
  }
  return 0
}
