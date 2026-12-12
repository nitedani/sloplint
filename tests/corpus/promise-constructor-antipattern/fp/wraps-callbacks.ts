export function delay(ms: number): Promise<void> {
  return new Promise((resolve) => setTimeout(resolve, ms))
}

export function firstMessage(socket: { once(event: string, listener: (data: string) => void): void }): Promise<string> {
  return new Promise((resolve) => socket.once('message', resolve))
}

export function withTimeout(source: Promise<number>, ms: number): Promise<number> {
  return new Promise((resolve, reject) => {
    const timer = setTimeout(() => reject(new Error('timed out')), ms)
    source.then(resolve, reject).finally(() => clearTimeout(timer))
    // ^ then-chain
  })
}
