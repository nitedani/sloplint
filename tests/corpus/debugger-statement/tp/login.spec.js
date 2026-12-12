import { test } from '@playwright/test'

test('logs in', async ({ page }) => {
  await page.goto('/login')
  await page.pause()
  // ^ debugger-statement
})
