export function setDecember(d: Date): Date {
  const copy = new Date(d.getTime())
  copy.setMonth(12)
  // ^ date-month-zero-indexed-bug
  return copy
}
