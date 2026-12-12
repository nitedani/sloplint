export function area(w: number, h: number) {
  const result = w * h
  // ^ single-use-alias
  return result
}
