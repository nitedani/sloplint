import { expect, test, vi } from 'vitest'

const response = 'mocked'
vi.mock('./api.js', () => ({ request: () => response }))

const { request } = await import('./api.js')

test('requests', () => {
  expect(request('/x')).toBe('mocked')
})
