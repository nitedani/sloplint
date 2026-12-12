export function check(role, line) {
  return role.toLowerCase() === 'admin' || line.charAt(0) === '#' || line.charAt(5) === ''
}
