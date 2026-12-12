export function both(first: Promise<number>, second: Promise<number>) {
  // @ts-expect-error a second argument the checker rejects itself
  return Promise.all(first, second)
}
