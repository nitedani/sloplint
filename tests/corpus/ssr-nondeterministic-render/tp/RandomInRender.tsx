import { useState } from 'react'

export function RandomList({ items }: { items: string[] }) {
  const [token] = useState(crypto.randomUUID())
  // ^ ssr-nondeterministic-render
  return (
    <ul data-token={token}>
      {items.map((item) => (
        <li key={Math.random()}>{item}</li>
        // ^ ssr-nondeterministic-render
      ))}
    </ul>
  )
}
