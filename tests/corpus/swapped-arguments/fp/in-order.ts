function area(width: number, height: number) {
  return width * height
}

function move(x: number, y: number) {
  return [x, y]
}

export function report(width: number, height: number, x: number, y: number) {
// ^ too-many-positional
  return [area(width, height), area(height, height), move(y, x)]
}

function contains(outer: string, inner: string) {
  return outer.startsWith(inner)
}

export const related = (outer: string, inner: string) => contains(outer, inner) || contains(inner, outer)
