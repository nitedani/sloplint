export function connect(url: string, retries = 3): string {
// ^ dead-default
  return `${url}?retries=${retries}`
}
