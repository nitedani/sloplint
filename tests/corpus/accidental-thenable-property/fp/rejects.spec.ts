function define(telefunctions: Record<string, unknown>): Record<string, unknown> {
  if ('then' in telefunctions) throw new Error('"then" is a reserved name')
  return telefunctions
}

export function rejectsThen(): string {
  try {
    define({ then: async () => {} })
    return 'accepted'
  } catch (error) {
    return String(error)
  }
}
