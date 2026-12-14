declare function describe(name: string, fn: () => void): void
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }
declare function readMode(): string

describe('mode', () => {
  it('overrides env without restoring', () => {
    process.env.APP_MODE = 'debug'
    // ^ test-order-state-leak
    expect(readMode()).toBe('debug')
  })

  it('expects default mode', () => {
    expect(readMode()).toBe('prod')
  })
})
