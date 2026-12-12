interface Circle {
  radius: number
}
interface Square {
  side: number
}
export function area(shape: Circle | Square) {
  if ('radius' in shape) return Math.PI * shape.radius ** 2
  // ^ in-narrowing
  return shape.side ** 2
}
