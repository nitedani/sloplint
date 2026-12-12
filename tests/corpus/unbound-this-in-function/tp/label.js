export function start(prefix) {
  return prefix + label()
}

function label() {
  return this.name
  // ^ unbound-this-in-function
}

export const root = (function () {
  return this
  // ^ unbound-this-in-function
})()
