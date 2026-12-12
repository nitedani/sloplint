import { useState } from 'react'

export function Todos() {
  const [items, setItems] = useState<string[]>([])
  const add = (text: string) => {
    items.push(text)
    // ^ direct-state-or-prop-mutation
    setItems(items)
  }
  return <button onClick={() => add('next')}>{items.length}</button>
}
