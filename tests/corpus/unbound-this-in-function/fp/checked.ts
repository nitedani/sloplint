export function start(prefix: string): string {
  return prefix + label()
}

function label(this: { name: string } | void): string {
  return this ? this.name : ''
}
