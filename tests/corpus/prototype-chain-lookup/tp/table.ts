const handlers: Record<string, () => string> = {
  start: () => 'started',
  stop: () => 'stopped',
}

export function run(name: string) {
  return handlers[name]()
  // ^ prototype-chain-lookup
}

export function count(words: string[]) {
  const counts: Record<string, number> = {}
  for (const word of words) {
    const key: string = word.toLowerCase()
    counts[key] = (counts[key] ?? 0) + 1
    // ^ prototype-chain-lookup
  }
  return counts
}
