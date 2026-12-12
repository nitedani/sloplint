export function onShutdown(close: () => void): void {
  process.on('SIGINT', () => {
    // ^ leaked-listener
    close()
    process.exit(130)
  })
}
