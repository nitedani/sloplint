export function on(event: string, handler: Function): void {
  // ^ weak-boundary-type
  handler(event)
  // ^ unsafe-any-leak
}

export function configure(options: {}): string {
  // ^ weak-boundary-type
  return JSON.stringify(options)
}

export function tag(meta: Record<string, any> | undefined): string {
  // ^ weak-boundary-type
  return JSON.stringify(meta)
}
