interface HttpSocket {
  once(event: string, listener: () => void): void
  off(event: string, listener: () => void): void
}

export function trackDisconnect(req: { socket: HttpSocket }, onAbort: () => void): void {
  req.socket.once('close', onAbort)
  // ^ socket-once-listener-leak
}
