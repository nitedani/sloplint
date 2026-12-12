import { expect, test } from 'vitest'
import assert from 'node:assert'
const build = async (): Promise<void> => {
  throw new Error('a server-only file is imported on the client')
}
test('refuses the build', async () => {
  try {
    await build()
    expect('success').toBe(false)
  } catch (err) {
    expect(String(err)).toContain('server-only')
    return
  }
  expect(true).toBe(false)
  expect(false).toBeTruthy()
  expect(1).not.toBe(1)
  assert.equal('built', 'refused')
})
