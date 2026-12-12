import { useMemo } from 'react'
declare function createStore(name: string): { name: string }
export function Page() {
  const store = useMemo(() => createStore('page'), [])
  return <Header name={store.name} />
}
function Header({ name }: { name: string }) {
  return <h1>{name}</h1>
}
