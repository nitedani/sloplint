let connecting = false
// ^ impossible-states module-state
let socket: WebSocket | null = null
// ^ module-state
let lastError: string | null = null
// ^ module-state

export function connect(url: string): void {
  connecting = true
  lastError = null
  socket = null
  const next = new WebSocket(url)
  next.onopen = () => {
    socket = next
    connecting = false
  }
  next.onerror = () => {
    lastError = 'connection failed'
    connecting = false
  }
}

export function isReady(): boolean {
  return !connecting && socket !== null && lastError === null
}
