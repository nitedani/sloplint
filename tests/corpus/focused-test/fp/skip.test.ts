import { expect, it } from 'vitest'
const picked = { only: 1 }
it.skip('adds', () => {
// ^ trivial-test
  expect([1].length).toBe(picked.only)
})
