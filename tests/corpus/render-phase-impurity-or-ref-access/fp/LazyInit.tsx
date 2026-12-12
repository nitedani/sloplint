import { useRef } from 'react'

class Store {
  size = 0
}

export function Panel({ title }: { title: string }) {
  const store = useRef<Store | null>(null)
  if (store.current === null) store.current = new Store()
  return <h2>{title}</h2>
}
