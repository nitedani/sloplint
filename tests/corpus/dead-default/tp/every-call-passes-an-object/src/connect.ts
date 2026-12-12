export function connect(url: string, opts: { retries?: number } = {}): string {
// ^ dead-default
  return `${url}?retries=${opts.retries ?? 3}`
}
