export function load(read: () => string) {
  try {
    return read()
  } catch (e) {}
  // ^ swallowed-error
  return ''
}
