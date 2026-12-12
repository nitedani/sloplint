interface User {
  name: string
}
export function userName(user: User | undefined) {
  if (!user) return ''
  // ^ empty-string-sentinel
  return user.name
}
export function readName(raw: string) {
  try {
    return String(JSON.parse(raw))
  } catch (error) {
    console.warn(error)
    return ''
    // ^ empty-string-sentinel
  }
}
