type Item = { kind: string; parts: number[] }
export class Planner {
  plan = (items: Item[], strict: boolean) => {
    // ^ cognitive-complexity
    let total = 0
    for (const item of items) {
      if (item.kind === 'a') {
        for (const part of item.parts) {
          if (part > 10 && strict) {
            total += part
          } else if (part > 5 || !strict) {
            total -= part
          } else {
            total += 1
          }
        }
      } else if (item.kind === 'b') {
        while (total > 100) {
          total = total > 1000 ? total / 10 : total - 1
        }
      }
    }
    return total
  }
}
