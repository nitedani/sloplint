import { loadDefaults, loadUser } from 'config-store'

export function settings(prefer: boolean) {
  let current = loadDefaults()
  if (prefer) {
    current = loadUser()
  }
  return current
}

export function guarded() {
  let current = loadDefaults()
  try {
    current = loadUser()
  } catch (error) {
    console.warn('no user settings', error)
  }
  return current
}

export function counted() {
  let count = 0
  count = loadUser().length
  return count
}
