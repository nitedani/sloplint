export function one(a?: string, b?: string, c?: string, d?: string, e?: string) {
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

export function two(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a === undefined ? {} : { a }),
    ...(b === undefined ? {} : { b }),
    ...(c === undefined ? {} : { c }),
    ...(d === undefined ? {} : { d }),
    ...(e === undefined ? {} : { e }),
  }
}

export function three(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a != null ? { a: a } : {}),
    ...(b != null ? { b: b } : {}),
    ...(c != null ? { c: c } : {}),
    ...(d != null ? { d: d } : {}),
    ...(e != null ? { e: e } : {}),
  }
}

export function four(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(undefined !== a ? { a } : {}),
    ...(undefined !== b ? { b } : {}),
    ...(undefined !== c ? { c } : {}),
    ...(undefined !== d ? { d } : {}),
    ...(undefined !== e ? { e } : {}),
  }
}
