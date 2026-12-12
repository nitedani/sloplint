import { expect, test } from 'vitest'

function load(): unknown {
  return { a: 1 }
}

test('loads plain data', () => {
  const data = load()
  expect(JSON.parse(JSON.stringify(data))).toEqual({ a: 1 })
})
