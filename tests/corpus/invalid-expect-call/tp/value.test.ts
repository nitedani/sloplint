import { expect, test } from 'vitest'

test('checks nothing', () => {
  const value = [1, 2].includes(2)
  expect(value)
  // ^ invalid-expect-call
  expect(value).toBeTruthy
  // ^ invalid-expect-call
  expect().toBe(undefined)
  // ^ invalid-expect-call
})
