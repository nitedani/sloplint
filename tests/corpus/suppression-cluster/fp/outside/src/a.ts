import { openStore } from 'kv-store'

export function readA(key: string) {
  // @ts-expect-error the store's types lag behind
  const raw = openStore().getAll(key)
  const all = (openStore() as any).keys()
  // ^ double-cast
  return [raw, all]
}
