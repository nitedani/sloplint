interface User {
  id: string
  active: boolean
}

export function firstActive(users: User[], id: string): User | undefined {
  return users.find((user) => {
    if (user.id === id) {
      return user.active
    }
    return false
  })
}
