import { useEffect, useState } from 'react'

export function Presses({ target }: { target: EventTarget }) {
  const [presses, setPresses] = useState(0)
  useEffect(() => {
    const onPress = () => setPresses(presses + 1)
    // ^ stale-state-in-deferred-callback
    target.addEventListener('keydown', onPress)
    return () => target.removeEventListener('keydown', onPress)
  }, [target])
  return <p>{presses}</p>
}
