import { useEffect, useState } from 'react'

export function Editor() {
  // ^ effect-cascade
  const [draft, setDraft] = useState('')
  useEffect(() => setDraft(''), [draft])
  // ^ derived-state-effect
  return <p>{draft}</p>
}
