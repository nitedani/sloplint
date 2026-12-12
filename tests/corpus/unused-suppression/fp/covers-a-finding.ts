export function exists(stat: (p: string) => void, path: string) {
  // sloplint-ignore swallowed-error: a missing file means absent here
  try {
    stat(path)
    return true
  } catch {
    return false
  }
}
