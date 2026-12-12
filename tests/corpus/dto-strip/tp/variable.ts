export interface User {
  id: string
  name: string
  password: string
  salt: string
  token: string
}

export function publicUser(user: User) {
  const { password: _password, salt: _salt, token: _token, ...rest } = user
  // ^ dto-strip
  return rest
}
