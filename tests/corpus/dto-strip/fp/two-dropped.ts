export interface User {
  id: string
  name: string
  password: string
  salt: string
}

export function publicUser(user: User) {
  const { password: _password, salt: _salt, ...rest } = user
  return rest
}
