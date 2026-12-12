import { useState } from 'react'

export function Todos() {
  const [items, setItems] = useState<string[]>([])
  const add = (text: string) => {
    const next = [...items]
    next.push(text)
    setItems(next)
  }
  return <button onClick={() => add('next')}>{items.length}</button>
}
