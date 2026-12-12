import { loadDefaults, loadUser } from 'config-store'

export function settings() {
  let current = loadDefaults()
  // ^ dead-overwrite-before-read
  current = loadUser()
  return current
}
