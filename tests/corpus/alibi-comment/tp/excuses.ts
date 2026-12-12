export function name(user: { name?: string }) {
  // just in case the API omits it
  // ^ alibi-comment
  return user.name ?? 'anonymous'
}
export function read(load: () => string) {
  try {
    return load()
  } catch (error) {
    // to be safe, fall back to an empty config
    // ^ alibi-comment
    console.error(error)
    return ''
    // ^ empty-string-sentinel
  }
}
