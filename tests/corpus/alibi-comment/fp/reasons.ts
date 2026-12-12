export function name(user: { name?: string }) {
  // The public API omits the name for deleted accounts.
  return user.name ?? 'anonymous'
}
// Callers pass defensive copies, so this sorts in place.
export function sortInPlace(values: number[]) {
  return values.sort((a, b) => a - b)
}
