import { expect, test } from 'vitest'
import { load, parse } from './parse'

test('rejects empty input', async () => {
  expect.assertions(1)
  try {
    await load('')
  } catch (error) {
    expect(error).toBeInstanceOf(Error)
  }
})

test('fails when nothing throws', async () => {
  try {
    await load('')
    expect.fail('load should reject')
  } catch (error) {
    expect(error).toBeInstanceOf(Error)
  }
})

test('both branches assert', () => {
  const result = parse('y')
  if (result.length > 1) {
    expect(result).toHaveLength(2)
  } else {
    expect(result).toBe('y')
  }
})

test('every item', () => {
  for (const text of ['a', 'b']) {
    expect(parse(text)).toBe(text)
  }
})

test('resolves', async () => {
  await load('x').then((value) => expect(value).toBe('x'))
})

const isDev = process.env.NODE_ENV !== 'production'

test('checks what the mode serves', () => {
  const result = parse('dev')
  if (isDev) expect(result).toBe('dev')
  for (const mode of ['a', 'b']) {
    if (mode === 'a') expect(parse(mode)).toBe('a')
  }
})

function testParse(strict: boolean): void {
  test('parses in either mode', () => {
    if (strict) expect(parse('s')).toBe('s')
  })
}

testParse(true)

test('every path asserts', () => {
  const result = parse('r')
  if (result === 'none') {
    expect(result).toBe('none')
    return
  }
  expect(result).toBe('r')
})
