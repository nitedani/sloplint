export function start(stop: () => void) {
  process.on('SIGINT', () => stop())
}
