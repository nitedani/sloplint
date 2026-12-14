declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }

let adapter: (() => string) | undefined
let installed = false

function setBroadcastAdapter(next: (() => string) | undefined) {
  adapter = next
  installed = true
  // ^ test-order-state-leak
}

function getBroadcastAdapter(): (() => string) | undefined {
  return installed ? adapter : undefined
}

it('swaps and restores adapter', () => {
  const prev = getBroadcastAdapter()
  try {
    setBroadcastAdapter(() => 'fake')
    expect(getBroadcastAdapter()?.()).toBe('fake')
  } finally {
    setBroadcastAdapter(prev)
  }
})
