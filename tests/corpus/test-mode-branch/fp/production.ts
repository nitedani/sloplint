export function delay() {
  if (process.env.NODE_ENV === 'production') return 100
  return Number(process.env.DELAY ?? 500)
}
