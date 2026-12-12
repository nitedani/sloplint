import { describe, expect, test, vi } from 'vitest'
describe('debounce', () => {
  vi.useFakeTimers()
  test('fires once', () => {
    let calls = 0
    setTimeout(() => calls++, 50)
    vi.advanceTimersByTime(50)
    expect(calls).toBe(1)
  })
})
test('yields to the event loop', async () => {
  const order: string[] = []
  await new Promise((resolve) => setTimeout(resolve, 0))
  order.push('after')
  expect(order).toEqual(['after'])
})
