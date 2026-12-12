import { expect, test } from '@playwright/test'
test('shows the toast', async ({ page }) => {
  await page.goto('/')
  await page.waitForTimeout(500)
  // ^ time-in-test
  await expect(page.getByText('Saved')).toBeVisible()
})
