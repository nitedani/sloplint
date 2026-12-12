import { expect, test, vi } from 'vitest'
import { request } from './api'

const mocks = vi.hoisted(() => ({ response: 'mocked' }))
const later = 'later'

vi.mock('./api', () => ({ request: () => mocks.response, lazy: () => later }))

export type Fixture = { url: string }

test('requests', () => {
  const fixture: Fixture = { url: '/x' }
  expect(request(fixture.url)).toBe('mocked')
})
