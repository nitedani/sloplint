export function load(read: () => string, report: (error: unknown) => void) {
  let config: string
  try {
    config = read()
  } catch (error) {
  // ^ catch-falls-through
    report(error)
  }
  return config.trim()
}
