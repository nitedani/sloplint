import { useCallback } from 'react'

export function Panel({ save }: { save: () => void }) {
  // eslint-disable-next-line no-extra-bind -- pass the handler as a bare function
  const onClick = useCallback(save.bind(undefined), [save])
  return <button onClick={onClick}>Save</button>
}
