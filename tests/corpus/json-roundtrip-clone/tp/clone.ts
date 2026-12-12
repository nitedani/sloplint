type Order = { id: string; placed: Date }

export function copy(order: Order): Order {
  const clone: Order = JSON.parse(JSON.stringify(order))
  // ^ json-roundtrip-clone unsafe-any-leak
  return clone
}
