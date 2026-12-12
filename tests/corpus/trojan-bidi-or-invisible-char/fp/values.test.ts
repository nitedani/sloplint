import { expect, test } from 'vitest'

const zeroWidthSpace = '​'
const bom = /^﻿?\d+/

test('strips the marker', () => {
  expect(`${zeroWidthSpace}1`.replace(zeroWidthSpace, '')).toMatchInlineSnapshot(`"​import:1"`)
  expect(bom.test('1')).toBe(true)
})
