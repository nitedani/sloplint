import { useEffect, useState } from 'react'

export function Title({ title }: { title: string }) {
  const [shown, setShown] = useState('')
  const format = (t: string) => t.trim()
  useEffect(() => {
    document.title = title
    setShown(format(title))
  }, [format, title])
  return <h1>{shown}</h1>
}
