import { expect, test } from '@playwright/test'

test('shows the title', async ({ page }) => {
  await page.goto('/')
  await expect(page.getByRole('heading')).toBeVisible()
  expect(await page.title()).toHaveLength(4)
})
