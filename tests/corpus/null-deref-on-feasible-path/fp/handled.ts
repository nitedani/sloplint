export function first(user: { name?: { first: string } }) {
  const name = user.name
  if (name == null) {
    return 'anonymous'
  }
  return name.first
}

export function fallback(user: { name?: { first: string } }) {
  const name = user.name ?? { first: 'anonymous' }
  return name.first
}

export function optional(user: { name?: { first: string } }) {
  if (user.name == null) console.warn('no name')
  return user.name?.first
}
