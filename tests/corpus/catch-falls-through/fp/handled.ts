export function load(read: () => string, report: (error: unknown) => void) {
  let config: string
  try {
    config = read()
  } catch (error) {
    report(error)
    config = 'default'
  }
  return config.trim()
}

export function exits(read: () => string, report: (error: unknown) => void) {
  let config: string
  try {
    config = read()
  } catch (error) {
    report(error)
    throw error
  }
  return config.trim()
}

export function checked(read: () => string, report: (error: unknown) => void) {
  let config: string | undefined
  try {
    config = read()
  } catch (error) {
    report(error)
  }
  return config ?? 'default'
}

export function initialized(read: () => string, report: (error: unknown) => void) {
  let config = 'default'
  try {
    config = read()
  } catch (error) {
    report(error)
  }
  return config.trim()
}

export function flagged(read: () => string, report: (error: unknown) => void) {
  let config: string
  let failed = false
  try {
    config = read()
  } catch (error) {
    report(error)
    failed = true
  }
  if (failed) return 'default'
  return config.trim()
}

export function asserted(read: () => string, assertUsage: (ok: boolean, message: string) => void) {
  let config: string
  try {
    config = read()
  } catch (error) {
    assertUsage(false, `cannot read the config: ${String(error)}`)
  }
  return config.trim()
}

export function optional(read: () => string, report: (error: unknown) => void) {
  let config: string | undefined
  try {
    config = read()
  } catch (error) {
    report(error)
  }
  return String(config)
}
