interface Emitter {
  once(event: string, listener: () => void): void
}

interface HttpSocket {
  once(event: string, listener: () => void): void
  removeListener(event: string, listener: () => void): void
}

export function watchBus(emitter: Emitter, onClose: () => void): void {
  emitter.once('close', onClose)
}

export function attachSocketGuard(socket: HttpSocket, onClose: () => void): () => void {
  socket.once('close', onClose)
  return () => {
    socket.removeListener('close', onClose)
  }
}
