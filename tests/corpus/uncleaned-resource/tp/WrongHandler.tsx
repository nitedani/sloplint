import { useEffect } from 'react'

export function Panel({ pick, cancel }: { pick: () => void; cancel: () => void }) {
  useEffect(() => {
    // ^ uncleaned-resource
    document.addEventListener('click', pick)
    return () => document.removeEventListener('click', cancel)
  }, [pick, cancel])
  return <p>Pick a card</p>
}
