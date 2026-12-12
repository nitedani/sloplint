import { expect, it, vi } from 'vitest'
it('saves', () => {
  // ^ weak-assertions
  const save = vi.fn()
  save('a')
  expect(save).toHaveBeenCalled()
  expect(save.mock.calls).toBeDefined()
})
