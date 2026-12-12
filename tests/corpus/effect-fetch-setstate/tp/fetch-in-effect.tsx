import { useEffect, useState } from 'react'
export function User({ id }: { id: string }) {
  const [name, setName] = useState('')
  useEffect(() => {
    // ^ effect-fetch-setstate
    fetch(`/api/users/${id}`)
    // ^ floating-promise then-chain
      .then((r) => r.text())
      .then((text) => setName(text))
  }, [id])
  return <p>{name}</p>
}
