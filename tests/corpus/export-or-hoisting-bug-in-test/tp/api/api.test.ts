import { expect, test, vi } from 'vitest'
import { request } from './api'

const response = 'mocked'

vi.mock('./api', () => ({ request: () => response, base: response }))
// ^ export-or-hoisting-bug-in-test

export const fixture = { url: '/x' }
// ^ export-or-hoisting-bug-in-test

test('requests', () => {
  expect(request(fixture.url)).toBe('mocked')
})
