import { useEffect, useState } from 'react'

export function Article() {
  const [query] = useState('')
  const [title, setTitle] = useState('')
  const [slug, setSlug] = useState('')
  useEffect(() => setTitle(query.toUpperCase()), [query])
  // ^ derived-state-effect
  useEffect(() => setSlug(query.toLowerCase()), [query])
  // ^ derived-state-effect
  return <p>{title}{slug}</p>
}
