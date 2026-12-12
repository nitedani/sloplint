export function start(port: number, logger: { log(message: string): void }) {
  console.warn('deprecated port', port)
  console.error('failed to bind')
  logger.log('listening')
  return port
}
