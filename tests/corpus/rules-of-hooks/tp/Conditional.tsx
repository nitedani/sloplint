import { useEffect, useState } from 'react'

export function Profile({ id, enabled }: { id: string; enabled: boolean }) {
  if (enabled) {
    const [name, setName] = useState(id)
    // ^ rules-of-hooks
    useEffect(() => setName(id), [id])
    // ^ rules-of-hooks
    return <p>{name}</p>
  }
  return null
}
