const calls: string[] = []

test('records calls', () => {
  calls.push('a')
  expect(calls).toEqual(['a'])
})
