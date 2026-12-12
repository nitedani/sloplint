import { openStore } from './store'

export function readB(key: string) {
  // @ts-expect-error the store's types lag behind
  const raw = openStore().getAll(key)
  // ^ unsafe-any-leak unsafe-any-leak
  const all = (openStore() as any).keys()
  // ^ double-cast unsafe-any-leak unsafe-any-leak unsafe-any-leak
  // @ts-expect-error the store's types lag behind
  const one = openStore().first()
  // ^ unsafe-any-leak unsafe-any-leak
  return [raw, all, one]
  // ^ unsafe-any-leak
}
