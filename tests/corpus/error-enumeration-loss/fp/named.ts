export function describe(error: Error) {
  return JSON.stringify({ message: error.message, stack: error.stack })
}

export function plain(value: { code: number }) {
  return JSON.stringify(value)
}
