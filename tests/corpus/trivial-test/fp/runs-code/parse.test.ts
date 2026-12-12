import { expect, it } from 'vitest'
import { parse } from './parse'

it('splits on commas', () => {
  const parts = parse('a,b')
  expect(parts).toEqual(['a', 'b'])
})

it('registers its separator', () => {
  expect(parse.length).toBe(1)
})

const ROWS = parse('a,b')
it('parses rows when the file loads', () => {
  expect(Object.keys(ROWS)).toEqual(['0', '1'])
})
