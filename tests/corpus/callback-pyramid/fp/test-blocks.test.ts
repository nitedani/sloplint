import { describe, expect, it } from 'vitest'
describe('sum', () => {
  it('adds', () => {
    const totals = [[1, 2]].map((pair) => pair.reduce((a, b) => a + b, 0))
    expect(totals).toEqual([3])
  })
})
