export function first(user: { name?: { first: string } }) {
  const name = user.name
  if (name == null) {
    console.warn('no name')
  }
  return name.first
  // ^ null-deref-on-feasible-path
}

export function size(config: { limits?: { size: number } }) {
  if (config.limits === undefined) {
    console.warn('no limits')
  }
  return config.limits.size
  // ^ null-deref-on-feasible-path
}
