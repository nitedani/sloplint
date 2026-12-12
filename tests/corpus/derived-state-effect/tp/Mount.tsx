import { useEffect, useState } from 'react'

export function Badge({ name }: { name: string }) {
  const [label, setLabel] = useState('')
  useEffect(() => setLabel(name.toUpperCase()), [])
  // ^ derived-state-effect
  return <b>{label}</b>
}
