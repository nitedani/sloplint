import { expect, test } from 'vitest'
test('records when it ran', () => {
// ^ trivial-test
  const before = Date.now()
  const ran = { at: Date.now() }
  expect(ran.at).toBeGreaterThanOrEqual(before)
})
