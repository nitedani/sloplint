export function isAdmin(roles: string[]): boolean {
  return roles.includes('admin')
}

export function isString(value: unknown): value is string {
  return typeof value === 'string'
}
