export function f0(a?: string, b?: string) {
  return { ...(a ? { a } : {}), ...(a !== undefined ? { b } : {}), ...(a !== undefined ? { a } : { a: 'x' }), ...(a !== b ? { a } : {}) }
}

export function f1(a?: string, b?: string) {
  return { ...(a ? { a } : {}), ...(a !== undefined ? { b } : {}), ...(a !== undefined ? { a } : { a: 'x' }), ...(a !== b ? { a } : {}) }
}

export function f2(a?: string, b?: string) {
  return { ...(a ? { a } : {}), ...(a !== undefined ? { b } : {}), ...(a !== undefined ? { a } : { a: 'x' }), ...(a !== b ? { a } : {}) }
}

export function f3(a?: string, b?: string) {
  return { ...(a ? { a } : {}), ...(a !== undefined ? { b } : {}), ...(a !== undefined ? { a } : { a: 'x' }), ...(a !== b ? { a } : {}) }
}

export function f4(a?: string, b?: string) {
  return { ...(a ? { a } : {}), ...(a !== undefined ? { b } : {}), ...(a !== undefined ? { a } : { a: 'x' }), ...(a !== b ? { a } : {}) }
}

export function f5(a?: string, b?: string) {
  return { ...(a ? { a } : {}), ...(a !== undefined ? { b } : {}), ...(a !== undefined ? { a } : { a: 'x' }), ...(a !== b ? { a } : {}) }
}
