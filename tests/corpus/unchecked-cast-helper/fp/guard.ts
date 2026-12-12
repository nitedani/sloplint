type User = { name: string }

export function asUser(value: unknown): User {
  if (typeof value !== 'object' || value === null || !('name' in value)) throw new TypeError('a user needs a name')
  return value as User
  // ^ unsafe-type-assertion
}
