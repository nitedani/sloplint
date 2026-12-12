import { describe, expect, it } from 'vitest'
import { add } from './math'

expect(add(1, 1)).toBe(2)
// ^ standalone-expect-outside-test

describe('add', () => {
  expect(add(1, 2)).toBe(3)
  // ^ standalone-expect-outside-test

  it('adds', () => {
    expect(add(1, 3)).toBe(4)
  })
})
