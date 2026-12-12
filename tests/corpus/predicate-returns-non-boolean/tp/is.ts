export function isAdmin(roles: string[]): string | undefined {
// ^ predicate-returns-non-boolean
  return roles.find((r) => r === 'admin')
}
