import { expect, test } from '@playwright/test'

test('shows the title', async ({ page }) => {
  await page.goto('/')
  expect(page.getByRole('heading')).toBeVisible()
  // ^ unawaited-async-assertion
})
