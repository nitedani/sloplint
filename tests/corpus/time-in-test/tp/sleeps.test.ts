import { expect, test } from 'vitest'
test('debounces', async () => {
  let calls = 0
  const run = () => calls++
  run()
  await new Promise((resolve) => setTimeout(resolve, 50))
  // ^ time-in-test
  expect(calls).toBe(1)
})
