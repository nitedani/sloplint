interface User {
  name: string
}
export function label(user: User) {
  return `user: ${user}`
  // ^ object-to-string
}
