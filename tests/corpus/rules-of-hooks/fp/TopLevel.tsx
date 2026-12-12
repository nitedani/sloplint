import { forwardRef, useEffect, useState } from 'react'

export function useName(id: string) {
  const [name] = useState(id)
  useEffect(() => {
    document.title = id
  }, [id])
  return name
}

export function Profile({ id }: { id: string }) {
  const name = useName(id)
  return <p>{name}</p>
}

export const Field = forwardRef<HTMLInputElement, { id: string }>((props, ref) => {
  const name = useName(props.id)
  return <input ref={ref} defaultValue={name} />
})
