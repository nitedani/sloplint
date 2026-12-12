import { useEffect, useState } from 'react'

export function Profile({ url }: { url: string }) {
  const [name, setName] = useState('')
  useEffect(() => {
    const controller = new AbortController()
    async function load() {
      const result = await fetch(url, { signal: controller.signal })
      setName(await result.text())
    }
    void load()
    return () => controller.abort()
  }, [url])
  return <p>{name}</p>
}
