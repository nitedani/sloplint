declare function size(value: number): number
test('rejects a value its type rules out', () => {
  expect(() => size('x' as unknown as number)).toThrow()
  expect(() => size(null as any)).toThrow()
})
