import { load } from './store'

function read(key: string) {
// ^ pure-forwarder
  return load(key)
}

export const value = read('theme')
