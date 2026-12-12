import { useMemo, useState } from 'react'

export function List({ items }: { items: string[] }) {
  return (
    <ul>
      {items.map((item) => {
        const upper = useMemo(() => item.toUpperCase(), [item])
        // ^ rules-of-hooks
        return <li key={item}>{upper}</li>
      })}
    </ul>
  )
}

export function createCounter() {
  const [count] = useState(0)
  // ^ rules-of-hooks
  return count
}
