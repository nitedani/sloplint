import { useEffect, useState } from 'react'

export function Search() {
  const [query] = useState('')
  const [title, setTitle] = useState('')
  const [slug, setSlug] = useState('')
  useEffect(() => {
    const onMessage = () => setTitle(query.trim())
    window.addEventListener('message', onMessage)
    return () => window.removeEventListener('message', onMessage)
  }, [query])
  useEffect(() => setSlug(title.toLowerCase()), [title])
  // ^ derived-state-effect
  return <p>{slug}</p>
}
