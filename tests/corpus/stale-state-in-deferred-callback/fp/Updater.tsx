import { useEffect, useState } from 'react'

const increment = (c: number) => c + 1

export function Ticker() {
  const [count, setCount] = useState(0)
  useEffect(() => {
    const id = setInterval(() => setCount(increment), 1000)
    return () => clearInterval(id)
  }, [])
  return <p>{count}</p>
}
