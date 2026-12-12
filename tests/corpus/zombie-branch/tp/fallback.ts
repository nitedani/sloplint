export function port(env: Record<string, string | undefined>) {
  const raw = env.PORT ?? '3000'
  if (raw === undefined) {
    // ^ zombie-branch
    throw new Error('PORT is not set')
  }
  return Number(raw)
}
