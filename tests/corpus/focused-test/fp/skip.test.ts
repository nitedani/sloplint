import { expect, it } from 'vitest'
const picked = { only: 1 }
it.skip('adds', () => {
  expect([1].length).toBe(picked.only)
})
