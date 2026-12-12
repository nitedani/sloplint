import { expect, test } from 'vitest'

function check(input: number, expected: number) {
  expect(input * 2).toBe(expected)
}

test('doubles', () => {
  check(1, 2)
  check(2, 4)
  check(3, 6)
})
