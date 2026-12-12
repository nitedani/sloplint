test('reads the part', () => {
// ^ trivial-test
  const part: unknown = { type: 'a', name: 'b', id: 'c', size: 1, tags: [] }
  const r = part as Record<string, unknown>
  // ^ type-assertion
  expect([r.type, r.name, r.id, r.size, r.tags]).toHaveLength(5)
})
