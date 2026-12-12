import { describe, expect, test } from 'vitest'
import { render } from './render'

test.concurrent('renders a', async () => {
  expect(render('a')).toMatchSnapshot()
  // ^ concurrent-snapshot-without-local-context
})

describe.concurrent('pages', () => {
  test('renders b', async () => {
    expect(render('b')).toMatchInlineSnapshot()
    // ^ concurrent-snapshot-without-local-context
  })
})
