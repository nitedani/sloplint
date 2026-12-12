export function split(items: Array<{ kind: string; parts: number[] }>) {
  const groups = items.map((item) => {
    let sum = 0
    for (const part of item.parts) {
      if (part > 10) {
        sum += part
      } else if (part > 5) {
        sum -= part
      }
    }
    return sum
  })
  let total = 0
  for (const group of groups) {
    if (group > 10) {
      for (const n of [group]) {
        if (n > 1 && n < 99) total += n
      }
    }
  }
  return total
}
