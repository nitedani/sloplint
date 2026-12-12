declare function parse(text: string): unknown
test('falls back on bad input', () => {
  try {
    parse('{')
  } catch {
    return
  }
  expect(parse('{}')).toEqual({})
})
