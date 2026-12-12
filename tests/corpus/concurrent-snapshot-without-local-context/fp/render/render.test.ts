import { expect, test } from 'vitest'
import { render } from './render'

test.concurrent('renders a', async ({ expect }) => {
  expect(render('a')).toMatchSnapshot()
})

test('renders b', () => {
  expect(render('b')).toMatchSnapshot()
})
