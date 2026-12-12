// @ts-check
export function start(prefix) {
  return prefix + label()
}

function label() {
  return this.name
}
