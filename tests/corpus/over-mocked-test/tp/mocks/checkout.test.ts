import { expect, it, vi } from 'vitest'
import { checkout } from './checkout'
import { send } from './mailer'
import { charge } from './payments'

vi.mock('./payments')
// ^ internal-mock
vi.mock('./mailer')
// ^ internal-mock
vi.mock('./inventory')
// ^ internal-mock

it('checks out', () => {
  // ^ over-mocked-test
  checkout('cart')
  expect(charge).toHaveBeenCalledWith('cart')
  expect(send).toHaveBeenCalled()
})
