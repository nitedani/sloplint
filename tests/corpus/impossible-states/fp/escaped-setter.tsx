import { useState } from 'react'

export function Report({ id }: { id: string }) {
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
  return <Retry onRefresh={() => void refresh()} onError={setError} label={loading ? '…' : (error ?? data)} />
}

function Retry({ onRefresh, onError, label }: { onRefresh: () => void; onError: (message: string) => void; label: string | null }) {
  return <button onClick={onRefresh} onBlur={() => onError('left')}>{label}</button>
}
