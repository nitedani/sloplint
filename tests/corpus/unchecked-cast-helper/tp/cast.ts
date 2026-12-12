type User = { name: string }

export function asUser(value: unknown) {
// ^ unchecked-cast-helper
  return value as User
}
