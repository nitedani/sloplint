export function weekend(day: string): boolean {
  switch (day) {
    case 'sat':
    case 'sun':
      return true
    case 'mon':
      if (day.length > 2) {
        return false
      } else {
        throw new Error(`unexpected day ${day}`)
      }
    default:
      return false
  }
}
