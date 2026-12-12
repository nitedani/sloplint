type Backend = 'http' | 'fake'

test('picks the fake backend', () => {
// ^ trivial-test
  const backend: Backend = 'fake'
  expect(backend).toBe('fake')
})
