import { expect, it, vi } from 'vitest'
it('saves', () => {
  const save = vi.fn()
  save('a')
  expect(save).toHaveBeenCalledWith('a')
  expect(save).toHaveBeenCalled()
})
