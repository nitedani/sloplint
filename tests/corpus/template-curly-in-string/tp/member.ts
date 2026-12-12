interface User {
  id: string
}

export function path(user: User): string {
  return "/users/${user.id}/settings"
  // ^ template-curly-in-string
}
