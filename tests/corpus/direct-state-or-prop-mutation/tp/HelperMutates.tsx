import { useState } from 'react'

type User = { name: string }

function rename(user: User, name: string) {
  user.name = name
}

export function Profile() {
  const [user, setUser] = useState<User>({ name: '' })
  const save = (name: string) => {
    rename(user, name)
    // ^ direct-state-or-prop-mutation
    setUser(user)
  }
  return <input value={user.name} onChange={(e) => save(e.target.value)} />
}
