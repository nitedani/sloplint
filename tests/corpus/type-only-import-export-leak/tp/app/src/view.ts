import { Store } from './store'
// ^ type-only-import-export-leak

export function render(store: Store): string {
  return store.items.join(',')
}
