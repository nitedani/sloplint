export function describe(user) {
  const name = user.profile.name
  const city = user?.profile?.address?.city ?? ''
  // ^ defensive-fallback-chain
  return `${name} ${city}`
}
