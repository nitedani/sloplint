export function id(user) {
  const { id } = user?.profile ?? {}
  const copy = { ...user?.profile }
  return [id, copy, `${user?.name}`, user?.profile?.name]
}
