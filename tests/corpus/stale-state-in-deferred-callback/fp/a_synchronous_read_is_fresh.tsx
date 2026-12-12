import { useEffect, useState } from 'react'

export function Mounts() {
  const [count, setCount] = useState(0)
  useEffect(() => {
    document.title = 'mounted'
    setCount(count + 1)
  }, [])
  return <p>{count}</p>
}
