function compare(actual: number, expected: number) {
  expect(actual).toBe(expected)
}

function inspect(state: { count: number }) {
  compare(state.count, 1)
}

function walk(n: number): void {
  if (n > 0) visit(n)
  else compare(n, 0)
}

function visit(n: number): void {
  walk(n - 1)
}

class EditPage {
  constructor(readonly page: { click(selector: string): Promise<void> }) {}

  async save() {
    await this.page.click('text=Save')
    await expect(this.page).toBeTruthy()
  }
}

test('helpers two levels down', () => {
  const state = { count: 0 }
  state.count += 1
  inspect(state)
})

test('a recursive helper', () => {
  const n = 3
  walk(n)
  visit(n)
})

test('a page object', async ({ page }) => {
  const edit = new EditPage(page)
  await page.click('text=Edit')
  await edit.save()
})

test('playwright', async ({ page }) => {
  await page.goto('/')
  await page.click('text=Open')
  await expect(page.getByRole('dialog')).toBeVisible()
})

test('testing library', async () => {
  const view = { text: '' }
  view.text = 'done'
  await waitFor(() => {
    expect(view.text).toBe('done')
  })
})

test('short', () => {
  const state = { count: 0 }
  state.count += 1
})
