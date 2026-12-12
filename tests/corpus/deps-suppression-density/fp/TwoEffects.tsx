import { useEffect } from 'react'

export function Panel({ title }: { title: string }) {
  // eslint-disable-next-line react-hooks/exhaustive-deps -- initialize the title
  useEffect(() => { document.title = title }, [])
  // eslint-disable-next-line react-hooks/exhaustive-deps -- initialize the panel
  useEffect(() => { document.body.dataset.panel = title }, [])
  return <p>{title}</p>
}
