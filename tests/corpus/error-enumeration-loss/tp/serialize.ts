export function describe(error: Error) {
  return JSON.stringify(error)
  // ^ error-enumeration-loss
}

export function payload(reason: unknown) {
  if (reason instanceof Error) {
    return { ...reason, at: Date.now() }
    // ^ error-enumeration-loss misused-spread
  }
  return { reason }
}
