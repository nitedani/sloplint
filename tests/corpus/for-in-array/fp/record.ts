export function names(settings: Record<string, number>) {
  const keys: string[] = []
  for (const key in settings) keys.push(key)
  return keys
}
