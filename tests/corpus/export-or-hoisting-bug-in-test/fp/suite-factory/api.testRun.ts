import { expect, test } from 'vitest'
import { request } from './api'

export function testRequests(base: string): void {
  test('requests', () => {
    expect(request(base)).toBe(base)
  })
}
