export function render() {
  const header = title.toUpperCase()
  // ^ temporal-dead-zone-read
  const title = 'Report'
  return header
}
