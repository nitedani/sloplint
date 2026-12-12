import { useEffect, useState } from 'react'

export function Ticker() {
  const [count, setCount] = useState(0)
  useEffect(() => {
    const id = setInterval(() => setCount(count + 1), 1000)
    // ^ stale-state-in-deferred-callback
    return () => clearInterval(id)
  }, [])
  return <p>{count}</p>
}
