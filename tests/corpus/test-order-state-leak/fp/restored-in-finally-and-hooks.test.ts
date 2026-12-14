declare function describe(name: string, fn: () => void): void
declare function beforeEach(fn: () => void): void
declare function afterEach(fn: () => void): void
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }
declare const vi: { unstubAllEnvs(): void; restoreAllMocks(): void }
declare function readMode(): string
declare function runCount(n: number): number

describe('isolated', () => {
  let count = 0

  beforeEach(() => {
    count = 0
  })

  afterEach(() => {
    vi.unstubAllEnvs()
    vi.restoreAllMocks()
  })

  it('restores env in finally', () => {
    const prev = process.env.APP_MODE
    process.env.APP_MODE = 'test-custom'
    try {
      expect(readMode()).toBe('test-custom')
    } finally {
      process.env.APP_MODE = prev
    }
  })

  it('uses beforeEach reset for outer let', () => {
    count += 1
    expect(runCount(count)).toBe(1)
  })
})
