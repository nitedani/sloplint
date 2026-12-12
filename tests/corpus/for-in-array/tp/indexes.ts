export function indexes(values: number[]) {
  const keys: string[] = []
  for (const key in values) keys.push(key)
  // ^ for-in-array
  return keys
}
