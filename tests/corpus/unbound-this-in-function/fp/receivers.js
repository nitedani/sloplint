export function Point(x) {
  this.x = x
}

Point.prototype.move = function (dx) {
  this.x += dx
}

export const counter = {
  count: 0,
  increment: function () {
    this.count += 1
  },
}

export const button = {
  onclick: function () {
    this.disabled = true
  },
}

function describe() {
  return this.name
}

export const described = describe.call({ name: 'x' })
