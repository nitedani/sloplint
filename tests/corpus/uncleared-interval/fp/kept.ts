export function start(tick: () => void) {
  const timer = setInterval(tick, 1000)
  return () => clearInterval(timer)
}
