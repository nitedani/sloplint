import type { Store } from './store'

export function render(store: Store): string {
  return store.items.join(',')
}
