export function name(user) {
  return (user?.profile).name
  // ^ unsafe-optional-chaining
}
