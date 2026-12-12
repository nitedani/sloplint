import { useLayoutEffect as sync, useRef, useState } from 'react'
// ^ import-alias

export function Editor({ page, initial }: { page: string; initial: string }) {
  const [draft, setDraft] = useState(initial)
  const cursor = useRef(0)
  sync(() => {
    // ^ reset-effect
    setDraft(initial)
    cursor.current = 0
  }, [page, initial])
  return <p>{draft}{cursor.current}</p>
}
