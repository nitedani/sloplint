import { useRef, useState } from 'react'

export function Clicks() {
  const clicks = useRef(0)
  const [shown, setShown] = useState(0)
  const click = () => {
    clicks.current += 1
    setShown(clicks.current)
  }
  return <button onClick={click} title={String(shown)}>{clicks.current}</button>
}
