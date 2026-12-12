import { useEffect, useState } from 'react'

export function Article() {
  // ^ effect-cascade
  const [title, setTitle] = useState('')
  const [slug, setSlug] = useState('')
  useEffect(() => setTitle(slug.toUpperCase()), [slug])
  // ^ derived-state-effect
  useEffect(() => setSlug(title.toLowerCase()), [title])
  // ^ derived-state-effect
  return <p>{title}</p>
}
