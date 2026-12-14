export function track(target: EventTarget, log: (type: string) => void, signal: AbortSignal) {
  target.addEventListener('click', () => log('click'), { signal })
  target.addEventListener('load', () => log('load'), { once: true })
}
export function subscribe(target: EventTarget, log: (type: string) => void) {
  const handler = () => log('resize')
  target.addEventListener('resize', handler)
  return () => target.removeEventListener('resize', handler)
}
declare const server: { on(event: string, handler: (req: { on(e: string, h: (c: string) => void): void }) => void): void }
server.on('request', (req) => {
  const chunks: string[] = []
  req.on('data', (chunk) => chunks.push(chunk))
  // ^ unbounded-stream-buffer
})
export function open(url: string, log: (type: string) => void) {
  const socket = new WebSocket(url)
  socket.addEventListener('message', () => log('message'))
  return socket
}

export function start(spawn: () => { stdout?: { on(e: string, h: (data: string) => void): void } }, log: (data: string) => void) {
  const child = spawn()
  child.stdout?.on('data', (data) => log(data))
}
export function receive(stream: { on(e: string, h: (data: string) => void): void }, log: (data: string) => void) {
  stream.on('data', (data) => log(data))
}
