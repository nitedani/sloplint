export function placeholders(size) {
  const empty = Array(size).fill({ name: undefined })
  return [...empty].map((block) => ({ ...block }))
}

export function zeros(size) {
  const rows = new Array(size).fill(0)
  rows[0] = 1
  return rows
}
