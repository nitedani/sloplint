function connect(
  url: string,
  {
    retries = 3,
    timeout = 1000,
    // ^ speculative-option
  }: { retries?: number; timeout?: number },
): string {
  return `${url}?retries=${retries}&timeout=${timeout}`
}

export const primary = connect('a', { retries: 5 })
export const replica = connect('b', {})
