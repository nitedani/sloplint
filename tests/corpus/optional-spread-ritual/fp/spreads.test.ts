function one(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a !== undefined ? { a } : {}),
    ...(b !== undefined ? { b } : {}),
    ...(c !== undefined ? { c } : {}),
    ...(d !== undefined ? { d } : {}),
    ...(e !== undefined ? { e } : {}),
  }
}

function two(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a === undefined ? {} : { a }),
    ...(b === undefined ? {} : { b }),
    ...(c === undefined ? {} : { c }),
    ...(d === undefined ? {} : { d }),
    ...(e === undefined ? {} : { e }),
  }
}

function three(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a != null ? { a: a } : {}),
    ...(b != null ? { b: b } : {}),
    ...(c != null ? { c: c } : {}),
    ...(d != null ? { d: d } : {}),
    ...(e != null ? { e: e } : {}),
  }
}

function four(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(undefined !== a ? { a } : {}),
    ...(undefined !== b ? { b } : {}),
    ...(undefined !== c ? { c } : {}),
    ...(undefined !== d ? { d } : {}),
    ...(undefined !== e ? { e } : {}),
  }
}

function five(a?: string, b?: string, c?: string, d?: string, e?: string) {
// ^ too-many-positional
  return {
    ...(a !== undefined ? { a } : {}),
    ...(b !== undefined ? { b } : {}),
    ...(c !== undefined ? { c } : {}),
    ...(d !== undefined ? { d } : {}),
    ...(e !== undefined ? { e } : {}),
  }
}

test('builds', () => {
  expect([one('x'), two('x'), three('x'), four('x'), five('x')]).toHaveLength(5)
})
