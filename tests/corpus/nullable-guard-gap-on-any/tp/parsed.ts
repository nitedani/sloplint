export function id(text: string) {
  const data = JSON.parse(text)
  // ^ unsafe-any-leak
  if (typeof data === 'object') {
    return data.id
    // ^ nullable-guard-gap-on-any unsafe-any-leak unsafe-any-leak
  }
  return undefined
}
