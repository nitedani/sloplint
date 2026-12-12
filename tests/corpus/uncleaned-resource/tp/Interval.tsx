import { useEffect } from 'react'

export function Clock({ tick }: { tick: () => void }) {
  useEffect(() => {
    // ^ uncleaned-resource
    setInterval(tick, 1000)
  }, [tick])
  return <p>Clock</p>
}
