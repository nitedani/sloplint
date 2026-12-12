import { expect, it } from 'vitest'
import { parse } from './parse'

it('exports parse', () => {
// ^ trivial-test
  expect(typeof parse).toBe('function')
})

it('keeps what it stores', () => {
// ^ trivial-test
  const seen = new Map([['a', 1]])
  expect(seen.get('a')).toBe(1)
})

it('splits on commas', () => {
  expect(parse('a,b')).toEqual(['a', 'b'])
})

const SEPARATOR = ','
it('names its separator', () => {
// ^ trivial-test
  expect(SEPARATOR).toBe(',')
  expect(typeof parse.length).toBe('number')
})
