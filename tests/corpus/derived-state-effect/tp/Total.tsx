import { useEffect, useState } from 'react'

export function Total({ prices }: { prices: number[] }) {
  const [total, setTotal] = useState(0)
  useEffect(() => {
  // ^ derived-state-effect
    setTotal(prices.reduce((a, b) => a + b, 0))
  }, [prices])
  return <p>{total}</p>
}
