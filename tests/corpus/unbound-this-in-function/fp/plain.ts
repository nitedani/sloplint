export function start(prefix: string): string {
  return prefix + label()
}

function label(): string {
  return this.name
  // ^ unsafe-any-leak unsafe-any-leak
}
