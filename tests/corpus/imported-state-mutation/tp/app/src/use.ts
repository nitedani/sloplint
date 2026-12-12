import { config, items } from './state'

export function add(text: string) {
  items.push(text)
  // ^ imported-state-mutation
  config.debug = true
  // ^ imported-state-mutation
}
