declare function load(id: string): Promise<{ items: string[] }>
declare function render(items: string[]): void
declare const log: { info(message: string): void }

// Two copies of a fragment wait for a third.
export async function first(id: string) {
  const page = await load(id)
  const items = page.items.filter((item) => item.length > 0)
  items.sort()
  if (items.length === 0) log.info('nothing to show')
  render(items)
  log.info(`rendered ${items.length}`)
  return items.length
}

export async function second(id: string) {
  log.info(`second ${id}`)
  const page = await load(id)
  const items = page.items.filter((item) => item.length > 0)
  items.sort()
  if (items.length === 0) log.info('nothing to show')
  render(items)
  log.info(`rendered ${items.length}`)
  return items
}
