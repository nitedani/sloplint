export function toC(a?: string, b?: string, c?: string, d?: string) {
// ^ too-many-positional
  return {
    ...(undefined !== a ? { a } : {}),
    ...(undefined !== b ? { b } : {}),
    ...(undefined !== c ? { c } : {}),
    ...(undefined !== d ? { d } : {}),
  }
}
