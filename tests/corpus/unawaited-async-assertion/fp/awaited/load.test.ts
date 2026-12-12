import assert from 'node:assert'
import { load } from './load'

test('loads', async () => {
  await expect(load()).resolves.toBe('ok')
  await assert.rejects(load())
})

test('returns', () => {
  return expect(load()).rejects.toThrow('no')
})
