import { useEffect, useState } from 'react'

export function ClientOnly({ children }: { children: string }) {
  const [hydrated, setHydrated] = useState(false)
  useEffect(() => setHydrated(true), [])
  const [path, setPath] = useState('')
  useEffect(() => {
    setPath(location.pathname)
  }, [])
  return hydrated ? <p title={path}>{children}</p> : null
}
