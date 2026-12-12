import { expect, test } from 'vitest'

test('settles', () => {
  let count = 0
  queueMicrotask(() => (count = 1))
  expect.poll(() => count).toBe(1)
  // ^ unawaited-async-assertion
})
