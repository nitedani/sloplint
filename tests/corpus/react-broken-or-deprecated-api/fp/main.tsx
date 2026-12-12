import { useState } from 'react'
import { createRoot } from 'react-dom/client'

function App({ step }: { step: number }) {
  const [last, setLast] = useState(step)
  if (last !== step) setLast(step)
  return <p>{last}</p>
}

export function mount(root: HTMLElement) {
  createRoot(root).render(<App step={1} />)
}
