declare function load(): string

export function read() {
  try {
    return load()
  } catch {
  // ^ swallowed-error
    // ignore
  }
  return ''
}
