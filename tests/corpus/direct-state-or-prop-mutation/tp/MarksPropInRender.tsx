export function Row({ item }: { item: { seen: boolean; label: string } }) {
  item.seen = true
  // ^ direct-state-or-prop-mutation
  return <li>{item.label}</li>
}
