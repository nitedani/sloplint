import { useEffect, useState } from 'react'

export function Results({ items }: { items: string[] }) {
  const [page, setPage] = useState<{ items: string[]; limit: number }>({ items: [], limit: 0 })
  const options = { limit: 10 }
  useEffect(() => {
    // ^ unstable-dep-effect-loop
    document.title = String(items.length)
    setPage({ items, limit: options.limit })
  }, [items, options])
  return <ul>{page.items.map((s) => <li key={s}>{s}</li>)}</ul>
}
