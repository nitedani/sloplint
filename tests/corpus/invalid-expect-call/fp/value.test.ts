import { expect, test } from 'vitest'

test('checks', () => {
  expect.assertions(2)
  const value = [1, 2].includes(2)
  expect(value).toBeTruthy()
  expect(value).not.toBe(false)
  expect(value).toEqual(expect.any(Boolean))
})
