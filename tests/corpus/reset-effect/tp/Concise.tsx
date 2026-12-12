import { useEffect, useState } from 'react'

export function Editor({ page }: { page: string }) {
  const [draft, setDraft] = useState('')
  useEffect(() => setDraft(''), [page])
  // ^ reset-effect
  return <p>{draft}</p>
}
