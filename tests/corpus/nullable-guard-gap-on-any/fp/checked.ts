export function id(text: string) {
  const data = JSON.parse(text)
  // ^ unsafe-any-leak
  if (typeof data === 'object' && data !== null) {
    return data.id
    // ^ unsafe-any-leak unsafe-any-leak
  }
  return undefined
}

export function truthy(text: string) {
  const data = JSON.parse(text)
  // ^ unsafe-any-leak
  if (data && typeof data === 'object') {
    return data.id
    // ^ unsafe-any-leak unsafe-any-leak
  }
  return undefined
}
