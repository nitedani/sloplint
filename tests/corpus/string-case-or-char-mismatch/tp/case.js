export function isAdmin(role) {
  return role.toLowerCase() === 'Admin'
  // ^ string-case-or-char-mismatch
}
