import { afterEach, describe, expect, it, vi } from 'vitest'
import { add } from './math'

afterEach(() => {
  vi.restoreAllMocks()
})
afterEach(() => {
  vi.useRealTimers()
})

const windows = process.platform === 'win32'

describe('add', () => {
  it('works', () => {
    expect(add(1, 1)).toBe(2)
  })

  it.each([1, 2])('handles %i', (n) => {
    expect(add(n, 0)).toBe(n)
  })

  it.each([3, 4])('handles %i', (n) => {
    expect(add(0, n)).toBe(n)
  })

  it.skipIf(windows)('counts', () => {
    expect(add(2, 2)).toBe(4)
  })

  it.runIf(windows)('counts', () => {
    expect(add(3, 3)).toBe(6)
  })
})

describe('sum', () => {
  it('works', () => {
    expect(add(2, 1)).toBe(3)
  })
})
