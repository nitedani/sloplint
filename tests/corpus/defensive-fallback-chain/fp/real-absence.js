export function describe(user) {
  const city = user?.profile?.address?.city ?? ''
  return `${city}`
}

export function label(user) {
  const name = user.profile.name
  const city = user?.profile?.address?.city ?? 'unknown'
  return `${name} ${city}`
}

export function short(user) {
  const name = user.profile.name
  const nick = user.profile?.nick ?? ''
  return `${name} ${nick}`
}
