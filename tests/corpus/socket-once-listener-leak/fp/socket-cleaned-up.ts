interface HttpSocket {
  once(event: string, listener: () => void): void
  off(event: string, listener: () => void): void
}

export async function runWithDisconnectGuard(
  req: { socket: HttpSocket },
  onAbort: () => void,
  run: () => Promise<void>,
): Promise<void> {
  req.socket.once('close', onAbort)
  try {
    await run()
  } finally {
    req.socket.off('close', onAbort)
  }
}
