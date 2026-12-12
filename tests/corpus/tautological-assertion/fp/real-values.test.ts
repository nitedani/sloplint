import { expect, test } from 'vitest'
test('sorts', () => {
  const sorted = [3, 1, 2].sort()
  expect(sorted).toEqual([1, 2, 3])
  expect(sorted.length).toBe(3)
})
