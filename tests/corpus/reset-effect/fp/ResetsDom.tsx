import { useEffect, useState } from 'react'

export function Editor({ page }: { page: string }) {
  const [draft, setDraft] = useState('')
  useEffect(() => {
    document.title = page
    setDraft('')
  }, [page])
  return <p>{draft}</p>
}
