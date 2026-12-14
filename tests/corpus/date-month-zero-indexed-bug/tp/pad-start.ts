export function formatDate(d: Date): string {
  const month = String(d.getMonth()).padStart(2, '0')
  // ^ date-month-zero-indexed-bug
  const day = String(d.getDate()).padStart(2, '0')
  return `${d.getFullYear()}-${month}-${day}`
}
