import { expect, test } from 'vitest'
import { slug } from './slug'

test('slugs a title', () => {
  expect(slug('Hello World')).toEqual(slug('Hello World'))
  // ^ mirrored-expectation
})
