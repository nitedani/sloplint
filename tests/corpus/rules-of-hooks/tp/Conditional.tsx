import { useEffect, useState } from 'react'

export function Profile({ id, enabled }: { id: string; enabled: boolean }) {
  if (enabled) {
    const [name] = useState(id)
    // ^ rules-of-hooks
    useEffect(() => {
    // ^ rules-of-hooks
      document.title = id
    }, [id])
    return <p>{name}</p>
  }
  return null
}
