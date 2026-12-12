import { useMemo } from 'react'
declare function createStore(name: string): { name: string }
export function Header() {
  const store = useMemo(() => createStore('header'), [])
  return <h1>{store.name}</h1>
}
export function Footer() {
  const store = useMemo(() => createStore('footer'), [])
  // ^ duplicate-store-factory
  return <p>{store.name}</p>
}
