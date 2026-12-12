test('rethrows', () => {
  expect(() => {
    throw new Error('boom')
  }).toThrow()
})
