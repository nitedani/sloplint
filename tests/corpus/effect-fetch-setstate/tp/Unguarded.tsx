import { useEffect, useState } from 'react'

export function Profile({ url }: { url: string }) {
  const [name, setName] = useState('')
  useEffect(() => {
    // ^ effect-fetch-setstate
    let stale = false
    async function load() {
      if (stale) return
      const result = await fetch(url)
      const text = await result.text()
      setName(text)
    }
    void load()
    return () => { stale = true }
  }, [url])
  return <p>{name}</p>
}
