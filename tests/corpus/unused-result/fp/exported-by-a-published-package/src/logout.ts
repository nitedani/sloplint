import { removeAccount } from './accounts'

export function logout(accounts: string[]) {
  removeAccount(accounts, 'old')
  removeAccount(accounts, 'stale')
}
