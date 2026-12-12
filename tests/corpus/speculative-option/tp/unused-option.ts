function connect(url: string, timeout = 1000): string {
// ^ speculative-option
  return `${url}?timeout=${timeout}`
}

export function run() {
  return [connect('a'), connect('b'), connect('c')]
}
