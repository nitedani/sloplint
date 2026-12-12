export function target() {
  return process.argv[2]!.trim()
  // ^ non-null-assertion
}

export function admin(users: { name: string; admin: boolean }[]) {
  return users.find((user) => user.admin)!.name
  // ^ non-null-assertion
}
