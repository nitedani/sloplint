import { removeAccount } from './accounts'

export function logout(accounts: string[]) {
  removeAccount(accounts, 'old')
  // ^ param-mutation
  removeAccount(accounts, 'stale')
}
