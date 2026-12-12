export function connect(url: string, retries?: number): string {
  return `${url}?retries=${retries ?? 3}`
}
