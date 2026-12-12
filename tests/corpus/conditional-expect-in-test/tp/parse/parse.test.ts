import { expect, test } from 'vitest'
import { load, parse } from './parse'

test('rejects empty input', async () => {
  try {
    await load('')
  } catch (error) {
    expect(error).toBeInstanceOf(Error)
    // ^ conditional-expect-in-test
  }
})

test('parses when present', () => {
  const result = parse('y')
  if (result.length > 0) {
    expect(result).toBe('y')
    // ^ conditional-expect-in-test
  }
})

test('rejects later', () => load('').catch((error) => expect(error).toBeInstanceOf(Error)))
// ^ conditional-expect-in-test
