declare function size(value: number): number
test('rejects anything', () => {
  const input: any = { length: 'x' }
  expect(() => size(input)).toThrow()
})
