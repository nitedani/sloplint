type Shape = { kind: 'circle'; r: number } | { kind: 'square'; side: number }

export function large(shapes: Shape[]): Shape[] {
  return shapes.filter((shape) => {
    switch (shape.kind) {
      case 'circle':
        return shape.r > 10
      case 'square':
        return shape.side > 10
      default:
        return false
    }
  })
}
