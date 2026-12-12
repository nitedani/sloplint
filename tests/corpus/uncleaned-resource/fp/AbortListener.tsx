import { useEffect } from 'react'

export function Panel({ pick }: { pick: () => void }) {
  useEffect(() => {
    const controller = new AbortController()
    const { signal } = controller
    document.addEventListener('click', pick, { signal })
    return () => controller.abort()
  }, [pick])
  return <p>Pick a card</p>
}
