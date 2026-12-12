import { describe, expect, it } from '@jest/globals'
import { add } from './math'

describe('loads', async () => {
  // ^ invalid-describe-callback
  const base = await Promise.resolve(1)
  it('adds', () => {
    expect(add(base, 1)).toBe(2)
  })
})

describe('returns', () =>
  // ^ invalid-describe-callback
  it('adds', () => {
    expect(add(1, 1)).toBe(2)
  }))
