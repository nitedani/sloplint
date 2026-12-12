import { beforeEach, describe, expect, it } from 'vitest'
import { add } from './math'

describe('add', () => {
  let base = 0

  beforeEach(() => {
    base = add(0, 1)
  })

  beforeEach(() => {
    // ^ duplicate-test-title-or-hook
    base = add(0, 1)
  })

  it('adds', () => {
    expect(add(base, 1)).toBe(2)
  })

  it('adds', () => {
    // ^ duplicate-test-title-or-hook
    expect(add(base, 2)).toBe(3)
  })
})
