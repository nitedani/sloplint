function ping(host: string, port = 80): string {
  return `${host}:${port}`
}

export function once() {
  return ping('localhost', 8080)
}
