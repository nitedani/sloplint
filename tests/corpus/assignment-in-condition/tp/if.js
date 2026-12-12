export function role(user, admin) {
  if (user = admin) {
  // ^ assignment-in-condition
    return 'admin'
  }
  return 'user'
}
