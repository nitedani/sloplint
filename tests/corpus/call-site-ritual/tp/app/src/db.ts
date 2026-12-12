export function open(name: string) {
  return { name }
}

export function lock(name: string) {
  return `${name}.lock`
}
