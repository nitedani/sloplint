test('rethrows', () => {
// ^ trivial-test
  expect(() => {
    throw new Error('boom')
  }).toThrow()
})
