import { useState } from 'react'
import { withFallback } from 'vike-react-query'
import { observer } from 'mobx-react-lite'

export const Countries = withFallback(() => {
  const [open] = useState(false)
  return <ul hidden={!open} />
})

const Movie = withFallback(
  ({ id }: { id: string }) => {
    const [title] = useState(id)
    return <h1>{title}</h1>
  },
  () => <p>Loading</p>,
)

export const Store = observer(withFallback(() => {
  const [count] = useState(0)
  return <p>{count}</p>
}))

export default withFallback(() => {
  const [page] = useState(Movie)
  return <div>{String(page)}</div>
})
