import { useRef } from 'react'

export function Field({ inputRef }: { inputRef: { current: HTMLInputElement | null } }) {
  const local = useRef<HTMLInputElement | null>(null)
  const attach = (el: HTMLInputElement | null) => {
    local.current = el
    inputRef.current = el
  }
  return <input ref={attach} />
}
