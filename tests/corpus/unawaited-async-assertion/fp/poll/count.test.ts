import { expect, test } from 'vitest'

test('settles', async () => {
  let count = 0
  queueMicrotask(() => (count = 1))
  await expect.poll(() => count).toBe(1)
})
