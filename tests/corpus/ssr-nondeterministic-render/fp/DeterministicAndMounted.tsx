import { useEffect, useState } from 'react'

export function DeterministicTime({ createdAt }: { createdAt: string }) {
  const [mounted, setMounted] = useState(false)
  useEffect(() => {
    setMounted(true)
  }, [])
  return (
    <div>
      <time>{new Date(createdAt).toLocaleDateString()}</time>
      <time suppressHydrationWarning>{Date.now()}</time>
      {mounted ? <span>{new Date().toLocaleTimeString()}</span> : null}
    </div>
  )
}
