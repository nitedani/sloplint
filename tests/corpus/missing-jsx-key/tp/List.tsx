export function List({ items }: { items: { id: string; name: string }[] }) {
  const rows = items.map((item) => <li>{item.name}</li>)
  // ^ missing-jsx-key
  return <ul>{rows}</ul>
}
