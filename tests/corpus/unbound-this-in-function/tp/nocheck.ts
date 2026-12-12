// @ts-nocheck
// ^ ts-ignore
export function start(prefix: string): string {
  return prefix + label()
}

function label(): string {
  return this.name
  // ^ unbound-this-in-function unsafe-any-leak unsafe-any-leak
}
