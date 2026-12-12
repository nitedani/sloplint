export function toA(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a !== undefined ? { a } : {}),
    ...(b !== undefined ? { b } : {}),
    ...(c !== undefined ? { c } : {}),
    ...(d !== undefined ? { d } : {}),
    ...(e !== undefined ? { e } : {}),
  }
}

export function toA2(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a === undefined ? {} : { a }),
    ...(b === undefined ? {} : { b }),
    ...(c === undefined ? {} : { c }),
    ...(d === undefined ? {} : { d }),
    ...(e === undefined ? {} : { e }),
  }
}
