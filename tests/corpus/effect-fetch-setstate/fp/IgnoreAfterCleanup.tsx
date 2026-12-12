import { useEffect, useState } from 'react'

export function Profile({ url }: { url: string }) {
  const [name, setName] = useState('')
  useEffect(() => {
    let stale = false
    async function load() {
      const result = await fetch(url)
      const text = await result.text()
      if (stale) return
      setName(text)
    }
    void load()
    return () => { stale = true }
  }, [url])
  return <p>{name}</p>
}
