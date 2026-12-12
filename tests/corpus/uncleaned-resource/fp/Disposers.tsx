import { useEffect, useLayoutEffect } from 'react'

export function Panel({ channel, refresh }: { channel: string; refresh: () => void }) {
  useEffect(() => {
    const connection = new BroadcastChannel(channel)
    return () => connection.close()
  }, [channel])
  useLayoutEffect(() => document.addEventListener('click', refresh, { once: true }), [refresh])
  return <p>{channel}</p>
}
