export function name(user?: { profile: { name: string } }): string {
  return (user?.profile).name
}
