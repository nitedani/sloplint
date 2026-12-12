import { useEffect, useMemo, useState } from 'react'

export function Results({ items }: { items: string[] }) {
  const [shown, setShown] = useState<string[]>([])
  const options = useMemo(() => ({ limit: 10 }), [])
  useEffect(() => {
    document.title = String(items.length)
    setShown(items.slice(0, options.limit))
  }, [items, options])
  return <ul>{shown.map((s) => <li key={s}>{s}</li>)}</ul>
}
