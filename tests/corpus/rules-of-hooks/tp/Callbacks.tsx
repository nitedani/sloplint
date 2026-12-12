import { useMemo, useState } from 'react'
import { withFallback } from 'vike-react-query'

export const Rows = withFallback(() => {
  const rows = ['a', 'b'].map((row) => {
    const [value] = useState(row)
    // ^ rules-of-hooks
    return value
  })
  return <p>{rows.join()}</p>
})

export const Total = useMemo(() => {
  const [sum] = useState(0)
  // ^ rules-of-hooks
  return sum
}, [])

export const handlers = register(() => {
  const [count] = useState(0)
  // ^ rules-of-hooks
  return count
})

declare function register(handler: () => number): number
