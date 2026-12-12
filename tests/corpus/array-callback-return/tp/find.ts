interface User {
  id: string
  active: boolean
}

export function firstActive(users: User[], id: string): User | undefined {
  return users.find((user) => {
  // ^ array-callback-return
    if (user.id === id) {
      return user.active
    }
  })
}
