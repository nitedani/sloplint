declare function describe(name: string, fn: () => void): void
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }
declare function runWithRetries(n: number): number

describe('counter', () => {
  let retries = 0

  it('mutates outer let without reset', () => {
    retries = 3
    // ^ test-order-state-leak
    expect(runWithRetries(retries)).toBe(3)
  })

  it('expects fresh counter', () => {
    expect(runWithRetries(retries)).toBe(0)
  })
})
