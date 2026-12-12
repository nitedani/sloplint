import { beforeEach, describe, expect, it } from 'vitest'
import { add } from './math'

function expectSum(a: number, b: number, sum: number): void {
  expect(add(a, b)).toBe(sum)
}

describe('add', () => {
  beforeEach(() => {
    expect(add(0, 0)).toBe(0)
  })

  it('adds', () => {
    expectSum(1, 2, 3)
  })
})
