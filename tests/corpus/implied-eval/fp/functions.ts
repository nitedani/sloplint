export function schedule(refresh: () => void) {
  return setTimeout(refresh, 100)
}
