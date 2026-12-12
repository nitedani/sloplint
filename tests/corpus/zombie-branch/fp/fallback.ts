export function port(env: Record<string, string | undefined>) {
  const raw = env.PORT
  if (raw === undefined) {
    throw new Error('PORT is not set')
  }
  return Number(raw)
}
