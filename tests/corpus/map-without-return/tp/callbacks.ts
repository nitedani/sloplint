export function prices(items: { price: number }[]) {
  return items.map((item) => {
    // ^ map-without-return
    item.price * 1.2
  })
}

export function cheap(items: { price: number }[]) {
  return items.filter(function (item) {
    // ^ map-without-return unnecessary-condition boolean-coercion-trap
    item.price < 10
  })
}

export function log(items: string[], write: (line: string) => void) {
  items.map((item) => write(item))
  // ^ map-without-return
}
