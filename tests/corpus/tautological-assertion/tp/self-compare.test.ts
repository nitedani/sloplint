import { expect, test } from 'vitest'
import assert from 'node:assert'
test('compares', () => {
  const value = [1, 2].length
  expect(value).toBe(value)
  // ^ tautological-assertion
  expect(true).toBeTruthy()
  // ^ tautological-assertion
  assert.equal('a', 'a')
  // ^ tautological-assertion
})
