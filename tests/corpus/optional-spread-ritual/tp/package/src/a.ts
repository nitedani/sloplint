export function toA(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a !== undefined ? { a } : {}),
    // ^ optional-spread-ritual
    ...(b !== undefined ? { b } : {}),
    ...(c !== undefined ? { c } : {}),
    ...(d !== undefined ? { d } : {}),
    ...(e !== undefined ? { e } : {}),
  }
}

export function toA2(f?: string, g?: string, h?: string) {
// ^ too-many-positional
  return {
    ...(f === undefined ? {} : { f }),
    ...(g === undefined ? {} : { g }),
    ...(h === undefined ? {} : { h }),
  }
}
