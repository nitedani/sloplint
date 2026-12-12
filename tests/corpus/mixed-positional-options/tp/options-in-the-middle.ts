export function connect(url: string, { retries }: { retries: number }, onError: (e: unknown) => void) {
  // ^ mixed-positional-options
  return { url, retries, onError }
}
