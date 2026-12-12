export function on(event: string, handler: (event: string) => void): void {
  handler(event)
}

export function configure(options: { retries: number }): string {
  return JSON.stringify(options)
}

export function keys(target: object): string[] {
  return Object.keys(target)
}

function internal(handler: Function): void {
  handler()
  // ^ unsafe-any-leak
}
export const run = (): void => internal(() => undefined)
