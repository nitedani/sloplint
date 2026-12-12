import { describe, expect, it } from 'vitest'
import { add } from './math'

describe('loads', async () => {
  const base = await Promise.resolve(1)
  it('adds', () => {
    expect(add(base, 1)).toBe(2)
  })
})
