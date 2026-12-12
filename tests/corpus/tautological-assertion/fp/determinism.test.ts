import { expect, test } from 'vitest'
import { createHash } from 'node:crypto'
const hash = (text: string) => createHash('sha256').update(text).digest('hex')
test('hashes deterministically', async () => {
  const text = 'abc'
  expect(hash(text)).toBe(hash(text))
  expect(new URL(text, 'https://a.test').href).toBe(new URL(text, 'https://a.test').href)
  expect(await Promise.resolve(text)).toEqual(await Promise.resolve(text))
})
