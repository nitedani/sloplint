import { expect, test } from 'vitest'

test('shows the button', () => {
  const button = document.createElement('button')
  expect(button).toBeVisible()
})
