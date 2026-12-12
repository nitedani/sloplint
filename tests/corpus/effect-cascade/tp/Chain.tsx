import { useEffect, useState } from 'react'

export function Article() {
  // ^ effect-cascade
  const [query] = useState('')
  const [title, setTitle] = useState('')
  const [slug, setSlug] = useState('')
  useEffect(() => setTitle(query.trim()), [query])
  // ^ derived-state-effect
  useEffect(() => setSlug(title.toLowerCase()), [title])
  // ^ derived-state-effect
  return <p>{slug}</p>
}
