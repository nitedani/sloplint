import { describe, expect, it } from '@jest/globals'
import { add } from './math'

describe('sync', () => {
  it('adds', () => {
    expect(add(1, 1)).toBe(2)
  })
})
