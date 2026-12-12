import { useState } from 'react'

declare function normalize(user: { name: string }): void

export function Profile() {
  const [user, setUser] = useState({ name: '' })
  const save = () => {
    normalize(user)
    setUser(user)
  }
  return <button onClick={save}>{user.name}</button>
}
