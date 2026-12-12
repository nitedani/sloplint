import { expect, test } from 'vitest'
import { paint } from './index'

test('paints', () => {
  expect(paint('x')).toContain('x')
})
