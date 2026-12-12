function area(width: number, height: number) {
  return width * height
}

export function report(width: number, height: number) {
  return area(height, width)
  // ^ swapped-arguments
}
