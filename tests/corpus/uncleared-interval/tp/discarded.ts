export function start(tick: () => void) {
  setInterval(tick, 1000)
  // ^ uncleared-interval
}
