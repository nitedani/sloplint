import { expect, test } from 'vitest'
test('is fast', () => {
  const start = Date.now()
  const out = [3, 1, 2].sort()
  expect(Date.now() - start).toBeLessThan(50)
  // ^ wall-clock-assertion
  expect(out).toEqual([1, 2, 3])
})
