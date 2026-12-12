import { useRef } from 'react'

export function Clicks() {
  const clicks = useRef(0)
  return <button onClick={() => { clicks.current += 1 }}>{clicks.current}</button>
  // ^ render-phase-impurity-or-ref-access
}
