import { expect, test } from 'vitest'
import assert from 'node:assert'
test('compares', () => {
// ^ trivial-test
  const value = [1, 2].length
  expect(value).toBe(value)
  // ^ tautological-assertion
  const box = { size: value }
  expect(box.size).toBe(box.size)
  // ^ tautological-assertion
  expect(1).toBe(1)
  // ^ tautological-assertion
  expect(true).toBeTruthy()
  // ^ tautological-assertion
  assert.equal('a', 'a')
  // ^ tautological-assertion
})
