export function known(point: { x: number }): boolean {
  const points = new Set([point])
  return points.has({ x: 1 })
  // ^ collection-misuse
}
