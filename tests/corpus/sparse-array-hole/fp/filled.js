export function indexes(count) {
  return [Array.from({ length: count }, (_, i) => i), Array(count).fill(0).map((_, i) => i), [...Array(count)].map((_, i) => i)]
}

export const columns = ['id', 'name']
