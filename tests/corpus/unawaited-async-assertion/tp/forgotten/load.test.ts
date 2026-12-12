import assert from 'node:assert'
import { load } from './load'

test('loads', () => {
  expect(load()).resolves.toBe('ok')
  // ^ unawaited-async-assertion
  assert.rejects(load())
  // ^ unawaited-async-assertion
})
