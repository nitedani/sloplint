import { useEffect, useState } from 'react'

export function Ticker() {
  const [count, setCount] = useState(0)
  useEffect(() => {
    const id = setTimeout(() => setCount(count + 1), 1000)
    return () => clearTimeout(id)
  }, [count])
  return <p>{count}</p>
}
