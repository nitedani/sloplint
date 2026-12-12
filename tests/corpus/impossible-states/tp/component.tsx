import { useState } from 'react'

export function Report({ id }: { id: string }) {
  // ^ impossible-states
  const [loading, setLoading] = useState(false)
  const [error, setError] = useState<string | null>(null)
  const [data, setData] = useState<string | null>(null)
  async function refresh() {
    setLoading(true)
    setError(null)
    setData(null)
    try {
      const response = await fetch(`/api/${id}`)
      setData(await response.text())
    } catch (e) {
      setError(String(e))
    } finally {
      setLoading(false)
    }
  }
  return <button onClick={refresh}>{loading ? '…' : (error ?? data)}</button>
}
