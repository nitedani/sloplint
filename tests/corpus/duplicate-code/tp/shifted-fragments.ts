declare function load(id: string): Promise<{ items: string[] }>
declare function render(items: string[]): void
declare const log: { info(message: string): void }

// The same run of statements, after 0, 1, 2 and 3 different leading statements.
export async function first(id: string) {
  const page = await load(id)
// ^ duplicate-code
  const items = page.items.filter((item) => item.length > 0)
  items.sort()
  if (items.length === 0) log.info('nothing to show')
  render(items)
  log.info(`rendered ${items.length}`)
  return items.length
}

export async function second(id: string) {
  void id
  // ^ meaningless-void
  const page = await load(id)
  const items = page.items.filter((item) => item.length > 0)
  items.sort()
  if (items.length === 0) log.info('nothing to show')
  render(items)
  log.info(`rendered ${items.length}`)
  return items
}

export async function third(id: string, limit: number) {
  if (limit < 0) throw new Error('limit')
  console.time(id)
  const page = await load(id)
  const items = page.items.filter((item) => item.length > 0)
  items.sort()
  if (items.length === 0) log.info('nothing to show')
  render(items)
  log.info(`rendered ${items.length}`)
  return items.slice(0, limit)
}

export async function fourth(id: string, limit: number) {
  const started = Date.now()
  if (!limit) return 0
  // ^ boolean-coercion-trap
  console.count(id)
  const page = await load(id)
  const items = page.items.filter((item) => item.length > 0)
  items.sort()
  if (items.length === 0) log.info('nothing to show')
  render(items)
  log.info(`rendered ${items.length}`)
  return Date.now() - started
}
