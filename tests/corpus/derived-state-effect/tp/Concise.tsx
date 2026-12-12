import { useEffect as sync, useState } from 'react'
// ^ import-alias

export function Status({ ready }: { ready: boolean }) {
  const [label, setLabel] = useState('')
  sync(() => setLabel(ready ? 'Ready' : 'Waiting'), [ready])
  // ^ derived-state-effect
  return <p>{label}</p>
}
