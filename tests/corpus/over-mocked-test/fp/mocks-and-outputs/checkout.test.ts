import { expect, it, vi } from 'vitest'
import { checkout } from './checkout'
import { charge } from './payments'

vi.mock('./payments')
// ^ internal-mock
vi.mock('./mailer')
// ^ internal-mock
vi.mock('./inventory')
// ^ internal-mock

it('checks out', () => {
  const result = checkout('cart')
  expect(charge).toHaveBeenCalledWith('cart')
  expect(result).toBe('sent to cart')
})
