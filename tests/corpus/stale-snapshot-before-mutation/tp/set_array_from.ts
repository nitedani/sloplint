export function finalizeTags(initial: readonly string[], isArchived: boolean): string[] {
  const tags = new Set(initial)
  const items = Array.from(tags)
  // ^ stale-snapshot-before-mutation
  if (isArchived) {
    tags.add('archived')
  }
  return items
}
