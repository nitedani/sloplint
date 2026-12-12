export function label(admin: boolean, name: string) {
  if (admin) {
    return name.toUpperCase()
  } else {
    return name.toLowerCase()
  }
}

export function code(kind: 'a' | 'b' | 'c') {
  switch (kind) {
  // ^ exhaustive-union
    case 'a':
      return 1
    case 'b':
      return 1
    default:
      return 2
  }
}

export const bytes = (message: string | Uint8Array) => (typeof message === 'string' ? new TextEncoder().encode(message) : Uint8Array.from(message))

export function overload(message: string | number[], from: (value: string | number[]) => number[]) {
  return typeof message === 'string' ? from(message) : from(message)
}
