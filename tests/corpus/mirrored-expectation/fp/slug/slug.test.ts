import { expect, test } from 'vitest'
import { slug } from './slug'

test('slugs a title', () => {
  expect(slug('Hello World')).toEqual('hello-world')
})

test('is deterministic', () => {
  expect(slug('Quick Fox')).toEqual(slug('Quick Fox'))
})
