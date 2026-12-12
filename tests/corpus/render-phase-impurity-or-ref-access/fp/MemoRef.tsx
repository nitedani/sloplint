import { useRef } from 'react'

export function Latest({ value }: { value: string }) {
  const last = useRef(value)
  if (value !== '') last.current = value
  return <p>{last.current}</p>
}
