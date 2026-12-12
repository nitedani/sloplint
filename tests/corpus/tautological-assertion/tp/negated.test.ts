import { expect, test } from 'vitest'
import assert from 'node:assert'
test('sorts', () => {
  const sorted = [3, 1, 2].sort()
  expect(sorted).toEqual([1, 2, 3])
  expect(1).not.toBe(2)
  // ^ tautological-assertion
  assert.notEqual('a', 'b')
  // ^ tautological-assertion
})
