import { load } from './store'

// The package's public name for it.
export function read(key: string) {
  return load(key)
}
