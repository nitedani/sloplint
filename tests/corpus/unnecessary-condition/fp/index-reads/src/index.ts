export function lookup(accounts: Record<string, string[]>, id: string, items: string[]) {
  const first = items[0] === undefined ? 'none' : items[0]
  // ^ nullish-default-opportunity
  return { ids: accounts[id] ?? [], first }
}
