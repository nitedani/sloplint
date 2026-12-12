export function connect(url: string, retries = 3): string {
  return `${url}?retries=${retries}`
}
