let _: unknown
// ^ module-state
export function a(f: () => number) {
  try {
    return f()
  } catch (e) {
    // ^ swallowed-error
    void e
    // ^ meaningless-void
    return 0
  }
}
export function b(f: () => number) {
  try {
    return f()
  } catch (e) {
    // ^ swallowed-error
    _ = e
    return 0
  }
}
