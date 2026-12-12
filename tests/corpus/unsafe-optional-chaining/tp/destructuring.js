export function id(user) {
  const { id } = user?.profile
  // ^ unsafe-optional-chaining
  return id
}
