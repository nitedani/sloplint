import { useEffect, useLayoutEffect } from 'react'

export function Panel({ title }: { title: string }) {
  // ^ deps-suppression-density
  // eslint-disable-next-line react-hooks/exhaustive-deps -- initialize the title
  useEffect(() => { document.title = title }, [])
  useLayoutEffect(() => {
    document.body.dataset.panel = title
  // eslint-disable-next-line react-hooks/exhaustive-deps -- initialize the panel
  }, [])
  useEffect(() => {
    document.body.dataset.label = title
  }, []) // eslint-disable-line react-hooks/exhaustive-deps -- initialize the label
  return <p>{title}</p>
}
