export function removeAccount(accounts: string[], name: string): string[] {
  const left = accounts.filter(a => a !== name)
  accounts.splice(0, accounts.length, ...left)
  return left
}
