interface RawSocket {
  once(event: string, listener: (err?: Error) => void): void
  removeListener(event: string, listener: (err?: Error) => void): void
}

export function awaitResponse(
  res: { socket: RawSocket; once(event: string, cb: () => void): void },
): Promise<void> {
  return new Promise((resolve, reject) => {
    res.socket.once('error', reject)
    // ^ socket-once-listener-leak
    res.once('finish', resolve)
  })
}
