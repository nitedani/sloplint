import { useEffect, useState } from 'react'

export function SafeActions({
  onSend,
  reportRender,
}: {
  onSend: (id: string, at: number, jitter: number) => void
  reportRender: (started: number) => void
}) {
  const started = Date.now()
  reportRender(started)
  const [clientId, setClientId] = useState('')
  useEffect(() => {
    const id = window.sessionStorage.getItem('client-id') ?? crypto.randomUUID()
    window.sessionStorage.setItem('client-id', id)
    setClientId(id)
  }, [])
  return (
    <button type="button" data-client={clientId} onClick={() => onSend(crypto.randomUUID(), Date.now(), Math.random())}>
      Send
    </button>
  )
}
